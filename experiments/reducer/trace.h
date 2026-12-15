#pragma once
#include "runtime/alloc.h"
#include "runtime/interrupt.h"
#include "kernel/kernel_exception.h"
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <array>
#include <algorithm>
#include <limits>

namespace lean::pilot {
using u32 = uint32_t;
using u64 = uint64_t;
using Clock = std::chrono::steady_clock;
struct Rule {
    u32 feature, threshold, le, gt;
};
using Features = std::array<u32, 8>;

struct Config {
    bool collect = false;
    bool sample = false;
    bool limit_sample = false;
    bool local = false;
    bool include_retry = false;
    bool cap_alternatives_only = false;
    u32 count = 0;
    std::array<Rule, 16> rules{};
    FILE *log = nullptr;
    Config() {
        if (auto path = std::getenv("MC_POLICY")) {
            FILE *f = std::fopen(path, "rb");
            if (!f || std::fread(&count, 4, 1, f) != 1 || count > rules.size())
                std::abort();
            for (u32 i = 0; i < count; i++) {
                auto &r = rules[i];
                if (std::fread(&r, 16, 1, f) != 1 || r.feature >= 8 || r.le > 4 || r.gt > 4)
                    std::abort();
            }
            if (std::fgetc(f) != EOF)
                std::abort();
            std::fclose(f);
        }
        collect = std::getenv("MC_COLLECT") != nullptr;
        sample = std::getenv("MC_SAMPLE") != nullptr;
        limit_sample = std::getenv("MC_PREFIX_60000") != nullptr;
        local = std::getenv("MC_LOCAL") != nullptr;
        include_retry = std::getenv("MC_ACCOUNT_RETRY") != nullptr;
        if (local) {
            if (collect)
                std::abort();
            // Only the field-first speculation has a local budget.
            for (auto const &r : rules)
                if (r.le == 2 || r.le == 3 || r.gt == 2 || r.gt == 3)
                    std::abort();
        }
        cap_alternatives_only = std::getenv("MC_CAP_ALTERNATIVES_ONLY") != nullptr;
        if (auto path = std::getenv("MC_TRACE")) {
            log = std::fopen(path, "wb");
            if (!log)
                std::abort();
        }
    }
    ~Config() {
        if (log)
            std::fclose(log);
    }
    u32 select(Features const &x) const {
        for (u32 i = 0; i < count; i++) {
            auto &r = rules[i];
            u32 a = x[r.feature] <= r.threshold ? r.le : r.gt;
            if (a != 4)
                return a;
        }
        return 0;
    }
};
inline Config const &config() {
    static Config c;
    return c;
}

// Exactly the first 64 calls to the conversion checker. No name, proof ID,
// corpus, finished time or future call count can enter the dispatcher.
struct Probe {
    u32 calls = 0, action = 0, forced = 0;
    Features x{};
    u64 start = 0;
    void begin(u32 choice) {
        calls = action = 0;
        forced = choice;
        x.fill(0);
        start = get_num_heartbeats();
    }
    void tick(u32 slot) {
        if (calls < 64)
            ++x[slot];
    }
    void enter() {
        if (++calls != 64)
            return;
        x[7] = static_cast<u32>(std::min<u64>(UINT32_MAX, get_num_heartbeats() - start));
        action = forced == 4 ? config().select(x) : forced;
        // Only lift our own speculative limit. An explicit caller budget
        // bypasses the entire experiment before a Probe can become live.
        if (forced == 4 && action == 0 && config().cap_alternatives_only)
            set_max_heartbeat(0);
    }
};
inline thread_local Probe *live = nullptr;
inline void tick(u32 feature) {
    if (live)
        live->tick(feature);
}
inline void enter() {
    if (live)
        live->enter();
}
inline bool route(u32 bit) { return live && (live->action & bit); }
size_t current_interrupt_count();

// Bound only the extra comparison. A nested speculation shares its outer
// limit. The stock remainder of a large valid proof can keep making progress.
template <class F> bool try_fields(F compare) {
    if (!config().local || get_max_heartbeat() != 0)
        return compare();
    scope_max_heartbeat cap(current_interrupt_count() + 500000);
    return compare();
}

struct Cost {
    u64 ticks = 0, ns = 0;
    u32 failure = 0;
};

// Retain only timings and feature counts. The original theorem is never rewritten.
template <class F> Cost measure(F &verify, Probe &p, u32 forced, size_t budget) {
    flet<Probe *> tag(live, &p);
    p.begin(forced);
    auto start = Clock::now();
    u32 failure = 0;
    if (!budget) {
        verify(); // reference failures propagate unchanged
    } else {
        try {
            scope_max_heartbeat cap(config().local ? 0 : current_interrupt_count() + budget);
            verify();
        } catch (heartbeat_exception const &) {
            failure = 1;
        } catch (stack_space_exception const &) {
            failure = 2;
        } catch (kernel_exception const &) {
            failure = 3;
        }
    }
    u64 elapsed =
        std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - start).count();
    return {get_num_heartbeats() - p.start, elapsed, failure};
}

template <class F> void run(F verify, u32 name, u32 type, u32 body) {
    auto &c = config();
    // One ordered file per process in collection mode. Stop labeling after
    // the fixed prefix, while keeping all later stock checks intact.
    static thread_local size_t captured = 0;
    bool past_prefix = c.collect && c.limit_sample && captured++ >= 60000;
    if (get_max_heartbeat() != 0 || past_prefix) {
        verify();
        return;
    }
    Probe p;
    std::array<Cost, 4> cost{};
    if (c.collect) {
        cost[0] = measure(verify, p, 0, 0);
        // A deterministic 1/64 sample plus every expensive declaration.
        // Sampling uses the finished stock cost only OFFLINE, never at dispatch.
        bool selected = !c.sample || (body % 64 == 0) || cost[0].ticks >= 300000;
        if (p.calls >= 64 && selected) {
            // All candidates get the same clean input. The reference already
            // succeeded. Limit only speculative work, never the reference.
            for (u32 a = 1; a <= 3; a++) {
                Probe trial;
                cost[a] = measure(verify, trial, a, 500000);
                // An exhausted trial that never reached the gate has no
                // complete prefix. Charge the failure, never a cheap success.
                if (trial.calls < 64 ? !cost[a].failure : trial.x != p.x)
                    std::abort();
            }
        }
    } else {
        // Shadow verifier. A resource limit triggers a complete clean retry.
        auto result = measure(verify, p, 4, 500000);
        cost[p.action] = result;
        if (result.failure) {
            flet<Probe *> untag(live, nullptr);
            auto before = Clock::now();
            auto ticks = get_num_heartbeats();
            verify();
            if (c.include_retry) {
                auto &r = cost[p.action];
                r.ns += std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - before)
                            .count();
                r.ticks += get_num_heartbeats() - ticks;
            }
        }
    }
    if (c.log) {
        std::fprintf(c.log, "%u,%u,%u,%u,%u", name, type, body, p.calls, p.action);
        for (auto x : p.x)
            std::fprintf(c.log, ",%u", x);
        for (auto &r : cost)
            std::fprintf(c.log, ",%llu,%llu,%u", (unsigned long long)r.ticks,
                         (unsigned long long)r.ns, r.failure);
        std::fputc('\n', c.log);
    }
}
} // namespace lean::pilot
