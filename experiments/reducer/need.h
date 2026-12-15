// Included in namespace lean after the stock reduction helpers.
namespace need {

struct Unsupported {
    const char *reason;
};
inline void require(bool ok, const char *why) {
    if (!ok)
        throw Unsupported{why};
}


#include "rules.h"

struct Code;
struct Entry;
struct Thunk;
struct Value {
    expr const *head;
    Entry *ctor;
    Thunk **fields;
    size_t payload = SIZE_MAX;
};
struct Thunk {
    Code *code;
    Thunk **locals;
    Value *value = nullptr;
};

// Code is local to this comparison. Compile one lambda or application
// spine on first demand. Closed subexpressions have a persistent thunk.
struct Code {
    expr const *source;
    unsigned captures;
    unsigned mask = 0;
    unsigned index = 0;
    expr_kind kind;
    Thunk *closed = nullptr;
    Code *next = nullptr;
    Entry *entry = nullptr;
    std::vector<Code *> args;
};

class Arena {
    static constexpr size_t bytes = 1 << 18;
    std::vector<std::unique_ptr<char[]>> pages;
    size_t cursor = bytes;

  public:
    template <class T, class... Args> T *make(Args... args) {
        static_assert(std::is_trivially_destructible_v<T> && alignof(T) == sizeof(void *));
        if (cursor + sizeof(T) > bytes) {
            require(pages.size() < 640, "arena");
            pages.emplace_back(new char[bytes]);
            cursor = 0;
        }
        char *p = pages.back().get() + cursor;
        cursor += sizeof(T);
        return new (p) T{args...};
    }
    Thunk **allocate(unsigned n) {
        if (!n)
            return nullptr;
        require(n <= 128, "allocation");
        if (cursor + n * sizeof(Thunk *) > bytes) {
            require(pages.size() < 640, "arena");
            pages.emplace_back(new char[bytes]);
            cursor = 0;
        }
        auto start = reinterpret_cast<Thunk **>(pages.back().get() + cursor);
        cursor += n * sizeof(Thunk *);
        return start;
    }
    size_t used() const { return pages.empty() ? 0 : (pages.size() - 1) * bytes + cursor; }
};

struct Entry {
    constant_info info;
    optional<expr> body;
    struct Rule {
        name ctor;
        expr rhs;
        unsigned nfields;
        Code *code = nullptr;
    };
    std::vector<Rule> rules;
    Fast fast = Fast::None;
    unsigned int_arity = 0;
    unsigned memo_arity = 0;
    bool int_constructor = false;
    Code *definition = nullptr;
    unsigned nat_arity = 0;
#ifdef REDUCER_PROFILE
    unsigned visits = 0;
#endif

    constructor_val const &constructor() const {
        require(info.is_constructor(), "constructor");
        return info.to_constructor_val();
    }

    Entry(constant_info const &i, levels const &ls) : info(i) {
        require(info.get_num_lparams() == length(ls), "universes");
        // Match is_delta. In 4.36.0 has_value() includes theorem proofs
        // (e.g. congrArg and Eq.symm) but never opaque declarations.
        require(!info.is_unsafe() && !info.is_opaque(), "opacity or safety");
        if (info.is_definition())
            require(info.to_definition_val().get_safety() == definition_safety::safe, "partial");
        if (info.has_value())
            body = some_expr(instantiate_value_lparams(info, ls));
        name const int_name("Int");
        if (info.is_constructor() && is_nil(ls)) {
            auto const &ctor = constructor();
            int_constructor =
                ctor.get_induct() == int_name && ctor.get_nparams() == 0 && ctor.get_nfields() == 1 &&
                (info.get_name() == name{"Int", "ofNat"} || info.get_name() == name{"Int", "negSucc"});
        }
        if (body && is_nil(ls)) {
            expr const *type = &info.get_type();
            while (is_pi(*type) && is_constant(binding_domain(*type), int_name)) {
                ++int_arity;
                type = &binding_body(*type);
            }
            if (is_pi(*type) || int_arity > 2)
                int_arity = 0;
            type = &info.get_type();
            while (is_pi(*type) && is_constant(get_app_fn(binding_domain(*type)))) {
                type = &binding_body(*type);
                ++memo_arity;
            }
            if (is_pi(*type) || memo_arity > 3 || !is_constant(get_app_fn(*type)))
                memo_arity = 0;
        }
        if (info.is_recursor()) {
            for (auto const &rule : info.to_recursor_val().get_rules())
                rules.emplace_back(rule.get_cnstr(),
                                   instantiate_lparams(rule.get_rhs(), info.get_lparams(), ls), rule.get_nfields());
        }
    }
};

template <class Primitive> class Machine {
    environment const &env;
    Primitive primitive;
    Arena arena;
    Equations rules;
    size_t folds = 0, selects = 0, lookups = 0;
    expr_map<Entry> entries;
    std::unordered_map<object *, Code> program;
    std::deque<expr> results;
    static constexpr unsigned count = 1 << 15;
    std::unique_ptr<Thunk *[]> shared = std::make_unique<Thunk *[]>(count);

    size_t steps = 0;
    size_t ops = 0;
    unsigned depth = 0;

    Entry *constant(expr const &e) {
        auto found = entries.find(e);
        if (found != entries.end())
            return &found->second;
        require(entries.size() < 65536, "constants");
        Entry data(env.get(const_name(e)), const_levels(e));
        data.fast = rules.classify(e);
        // Newer producer versions expose these two names as abbreviations.
        // Keep ordinary delta/iota reduction for those encodings.
        if (data.fast == Fast::Decide) {
            auto yes = env.find(const_name(rules.yes));
            auto no = env.find(const_name(rules.no));
            if (!yes || !no || !yes->is_constructor() || !no->is_constructor())
                data.fast = Fast::None;
        }
        if (e == *g_nat_succ)
            data.nat_arity = 1;
        else if (e == *g_nat_add || e == *g_nat_sub || e == *g_nat_mul ||
                 e == *g_nat_div || e == *g_nat_mod || e == *g_nat_beq || e == *g_nat_ble)
            data.nat_arity = 2;
        return &entries.emplace(e, std::move(data)).first->second;
    }

    // Nodes borrow expressions from the input, instantiated entries or
    // append-only kernel results. Their addresses remain live to teardown.
    Code *node(expr const &e) {
        auto [it, fresh] = program.try_emplace(e.raw());
        Code &c = it->second;
        if (!fresh)
            return &c;
        require(program.size() <= 65536, "program");
        c.source = &e;
        c.kind = e.kind();
        c.captures = get_loose_bvar_range(e);
        require(c.captures <= 128, "captures");
        if (!c.captures)
            c.closed = arena.make<Thunk>(&c, nullptr);
        if (is_bvar(e)) {
            require(to_proj_idx(bvar_idx(e), c.index), "variable");
            require(c.index < c.captures, "variable range");
        } else if (c.captures == 1) {
            c.mask = 1;
        } else if (c.captures <= 8) {
            for (unsigned i = 0; i < c.captures; ++i)
                if (has_loose_bvar(e, i))
                    c.mask |= 1u << i;
        }
        return &c;
    }

    // Specialize the head of a repeated application using the checked
    // definition bodies and kernel beta substitution. Unresolved projections,
    // recursors and arithmetic remain dynamic. No assumptions about names.
    size_t rewrites = 0;
    expr const *specialize(expr const &original) {
        auto &fn = get_app_fn(original);
        if (is_constant(fn)) {
            auto entry = constant(fn);
            if (!entry->body || entry->nat_arity || entry->int_arity || entry->fast != Fast::None)
                return &original;
        }
        expr current = original;
        for (unsigned i = 0; i < 16; ++i) {
            buffer<expr> rev;
            expr head = get_app_rev_args(current, rev);
            if (rev.size() > 128 || rewrites >= 2048)
                break;
            if (is_constant(head)) {
                auto entry = constant(head);
                if (!entry->body || entry->nat_arity || entry->int_arity || entry->fast != Fast::None)
                    break;
                head = *entry->body;
                expr const *p = &head;
                while (is_lambda(*p))
                    p = &binding_body(*p);
                if (!is_proj(*p)) {
                    auto const &fn = get_app_fn(*p);
                    if (!is_constant(fn) || !constant(fn)->info.is_recursor())
                        break;
                }
            } else if (is_proj(head) && !has_loose_bvars(head)) {
                auto field = primitive(head);
                if (!field)
                    break;
                head = *field;
            } else if (!is_lambda(head) || rev.empty()) {
                break;
            }
            current = apply_beta(head, rev.size(), rev.data());
            ++rewrites;
        }
        if (current.raw() == original.raw() || !is_app(current))
            return &original;
        require(get_loose_bvar_range(current) <= get_loose_bvar_range(original), "specialization");
        results.push_back(current);
        return &results.back();
    }

    void compile(Code *code) {
        auto source = code->source;
        switch (source->kind()) {
        case expr_kind::App:
            source = specialize(*source);
            while (is_app(*source)) {
                require(code->args.size() < 128, "application");
                code->args.push_back(node(app_arg(*source)));
                source = &app_fn(*source);
            }
            break;
        case expr_kind::Lambda:
            while (is_lambda(*source)) {
                require(++code->index <= 128, "lambda");
                source = &binding_body(*source);
            }
            break;
        case expr_kind::Let:
            code->args.push_back(node(let_value(*source)));
            source = &let_body(*source);
            break;
        case expr_kind::Proj:
            require(to_proj_idx(proj_idx(*source), code->index), "projection index");
            source = &proj_expr(*source);
            break;
        default:
            throw Unsupported{"compile"};
        }
        code->next = node(*source);
        if (code->kind == expr_kind::App && is_constant(*source)) {
            auto entry = constant(*source);
            code->next->entry = entry;
            if (entry->int_arity && entry->int_arity == code->args.size()) {
                if (!entry->definition)
                    entry->definition = node(*entry->body);
                require(!entry->definition->captures, "integer closure");
                code->entry = entry;
            } else if (entry->fast != Fast::None && entry->fast != Fast::Vector) {
                unsigned arity = entry->fast == Fast::All || entry->fast == Fast::Any ? 3 : 2;
                if (code->args.size() == arity)
                    code->entry = entry;
            }
        }
    }

    // Capture checks use every referenced variable. The hash only picks
    // a candidate. Wider environments get their own fresh closure.
    Thunk *delay(Code *code, Thunk **locals) {
        unsigned n = code->captures;
        if (!n)
            return code->closed;
        if (code->kind == expr_kind::BVar)
            return locals[code->index];
        if (n > 8)
            return arena.make<Thunk>(code, locals);
        uintptr_t key = reinterpret_cast<uintptr_t>(code) >> 3;
        for (unsigned bits = code->mask; bits; bits &= bits - 1)
            key = key * 53 + (reinterpret_cast<uintptr_t>(locals[__builtin_ctz(bits)]) >> 3);
        auto &slot = shared[(key * 11400714819323198485ULL) >> (64 - 15)];
        if (slot && slot->code == code) {
            unsigned bits = code->mask;
            while (bits) {
                unsigned i = __builtin_ctz(bits);
                if (locals[i] != slot->locals[i])
                    break;
                bits &= bits - 1;
            }
            if (!bits)
                return slot;
        }
        slot = arena.make<Thunk>(code, locals);
        return slot;
    }

    Value *force(Thunk *thunk) {
        if (!thunk->value) {
            scope_rec_depth guard;
            thunk->value = evaluate(thunk->code, thunk->locals);
        }
        return thunk->value;
    }

    // Primitive operations still go through Lean, including the size checks.
    Value *number(expr const &e, Thunk **args, unsigned n) {
        require(++ops < 100000, "arithmetic budget");
        expr application = e;
        for (unsigned i = 0; i < n; ++i) {
            auto value = force(args[i]);
            require(!value->fields && is_nat_lit_ext(*value->head), "nat");
            application = mk_app(application, *value->head);
        }
        auto result = primitive(application);
        require(static_cast<bool>(result), "nat op");
        results.push_back(*result);
        auto &head = results.back();
        Entry *ctor = is_constant(head) ? constant(head) : nullptr;
        if (ctor)
            require(ctor->constructor().get_nparams() == 0 && ctor->constructor().get_nfields() == 0,
                    "primitive ctor");
        return arena.make<Value>(&head, ctor, nullptr);
    }

    Value *small_nats[512]{};
    Value *nat_constructor(expr const &lit) {
        auto n = get_nat_val(lit);
        bool small = n.is_small() && n.get_small_value() < 512;
        if (small && small_nats[n.get_small_value()])
            return small_nats[n.get_small_value()];
        results.push_back(nat_lit_to_constructor(lit));
        auto &e = results.back();
        auto &head = get_app_fn(e);
        auto ctor = constant(head);
        require(ctor->constructor().get_nparams() == 0 &&
                ctor->constructor().get_nfields() == unsigned(is_app(e)), "Nat shape");
        auto fields = is_app(e) ? arena.allocate(1) : nullptr;
        if (fields)
            fields[0] = delay(node(app_arg(e)), nullptr);
        auto result = arena.make<Value>(&head, ctor, fields);
        if (small)
            small_nats[n.get_small_value()] = result;
        return result;
    }

    Code *reduce_rec(Entry &entry, Thunk **&args, Thunk **begin, Thunk **end) {
        recursor_val const &rec = entry.info.to_recursor_val();
        uint64_t prefix = uint64_t(rec.get_nparams()) + rec.get_nmotives() + rec.get_nminors();
        require(prefix + rec.get_nindices() < uint64_t(end - args), "recursor arity");
        unsigned index = rec.get_major_idx();
        require(index == prefix + rec.get_nindices(), "recursor index");
        Value major = *force(args[index]);
        if (is_nat_lit(*major.head))
            major = *nat_constructor(*major.head);
        require(major.ctor, "nonconstructor");
        auto const &ctor = major.ctor->constructor();
        for (auto &rule : entry.rules) {
            if (rule.ctor != major.ctor->info.get_name())
                continue;
            unsigned fields = ctor.get_nfields();
            require(fields == rule.nfields && prefix + fields <= 128, "fields");
            // Keep extra arguments. Replace indices and major by ctor fields.
            auto rest = args + index + 1;
            require(uint64_t(rest - begin) >= prefix + fields, "recursor stack");
            auto start = rest - fields - prefix;
            std::memmove(start, args, prefix * sizeof(Thunk *));
            for (unsigned i = 0; i < fields; ++i)
                start[prefix + i] = major.fields[ctor.get_nparams() + i];
            args = start;
            if (!rule.code)
                rule.code = node(rule.rhs);
            return rule.code;
        }
        throw Unsupported{"no rule"};
    }
    // A monomorphic function on one or two Int operands can repeat thousands
    // of times. Each key uses the exact instantiated function, constructor and
    // reduced natural payload, never just the numeric magnitude or a hash.
    struct Key {
        Entry const *entry;
        Entry const *head[2];
        size_t arg[2];
        bool operator==(Key const &) const = default;
    };
    struct Memo {
        Key key;
        Value *result;
    };
    std::unique_ptr<Memo[]> memo;
    size_t hits = 0, misses = 0;
    Value *int_call(Entry &entry, Thunk **args, Code *site = nullptr, Thunk **locals = nullptr) {
        Value *values[2];
        Key key{&entry};
        size_t h = reinterpret_cast<size_t>(&entry) >> 3;
        for (unsigned i = 0; i < entry.int_arity; ++i) {
            auto value = site ? strict(site->args[entry.int_arity - 1 - i], locals) : force(args[i]);
            values[i] = value;
            require(value->ctor && value->ctor->int_constructor, "Int constructor");
            if (value->payload == SIZE_MAX) {
                auto field = force(value->fields[0]);
                require(!field->fields && is_nat_lit_ext(*field->head), "int field");
                auto n = get_nat_val(*field->head);
                if (!n.is_small())
                    throw Unsupported{"large integer"};
                value->payload = n.get_small_value();
            }
            key.head[i] = value->ctor;
            key.arg[i] = value->payload;
            h = h * 103 + (reinterpret_cast<size_t>(key.head[i]) >> 3);
            h = h * 103 + key.arg[i];
        }
        if (!memo)
            memo = std::make_unique<Memo[]>(8192);
        auto &slot = memo[(h * 11400714819323198485ULL) >> (64 - 13)];
        if (slot.result && slot.key == key) {
            ++hits;
            return slot.result;
        }
        ++misses;
        scope_rec_depth guard;
        Thunk *saved[2];
        if (site) {
            for (unsigned i = 0; i < entry.int_arity; ++i)
                saved[i] = arena.make<Thunk>(site->args[entry.int_arity - 1 - i], locals, values[i]);
            args = saved;
        }
        auto result = evaluate(entry.definition, nullptr, args, entry.int_arity);
        slot = {key, result};
        return result;
    }

    std::unique_ptr<Value *[]> constructors = std::make_unique<Value *[]>(4096);
    Value *construct(Entry &entry, expr const &e, Thunk **args, unsigned n) {
        // A constructor is identified by its exact universe instance,
        // parameters and fields. Even proof fields participate.
        auto const &ctor = entry.constructor();
        require(uint64_t(ctor.get_nparams()) + ctor.get_nfields() == n, "ctor arity");
        uintptr_t h = reinterpret_cast<uintptr_t>(&entry) >> 3;
        for (unsigned i = 0; i < n; ++i)
            h = h * 103 + (reinterpret_cast<uintptr_t>(args[i]) >> 3);
        auto &slot = constructors[(h * 11400714819323198485ULL) >> (64 - 12)];
        if (slot && slot->ctor == &entry && (!n || std::equal(args, args + n, slot->fields)))
            return slot;
        auto fields = arena.allocate(n);
        if (n)
            std::copy_n(args, n, fields);
        slot = arena.make<Value>(&e, &entry, fields);
        return slot;
    }

    // Reuse monomorphic calls only when each argument reduced to the
    // identical value object. The table is private to this conversion.
    struct Apply {
        Entry *function;
        Value *args[3];
        Value *result;
    };
    std::unique_ptr<Apply[]> calls = std::make_unique<Apply[]>(16384);
    size_t reused = 0, fresh = 0;
    Value *cached(Entry &entry, Thunk **args, unsigned n) {
        uintptr_t h = reinterpret_cast<uintptr_t>(&entry) >> 3;
        Value *values[3];
        for (unsigned i = 0; i < n; ++i) {
            values[i] = force(args[i]);
            h = h * 103 + (reinterpret_cast<uintptr_t>(values[i]) >> 3);
        }
        unsigned index = (h * 11400714819323198485ULL) >> (64 - 14);
        for (unsigned probe = 0; probe < 8; ++probe) {
            auto &candidate = calls[index];
            if (!candidate.function)
                break;
            if (candidate.function == &entry && std::equal(values, values + n, candidate.args)) {
                ++reused;
                return candidate.result;
            }
            index = (index + 1) & 16383;
        }
        auto &slot = calls[index];
        ++fresh;
        scope_rec_depth guard;
        auto result = evaluate(entry.definition, nullptr, args, n);
        slot.function = &entry;
        std::copy_n(values, n, slot.args);
        slot.result = result;
        return result;
    }

    Value *booleans[2]{};
    Code *pred_code = nullptr;
    bool truth(Value *v) {
        if (v == booleans[1]) return true;
        if (v == booleans[0]) return false;
        require(!v->fields, "bool args");
        if (*v->head == rules.truth)
            return true;
        require(*v->head == rules.falsity, "bool");
        return false;
    }

    Value *boolean(bool b) {
        if (!booleans[b]) {
            auto &head = b ? rules.truth : rules.falsity;
            booleans[b] = force(node(head)->closed);
        }
        return booleans[b];
    }

    // Bind the list element once. The frame can escape into a thunk,
    // so it lives in the arena just like a regular beta reduction.
    Value *apply_one(Thunk *fn, Thunk **args) {
        auto code = fn->code;
        if (code->kind != expr_kind::Lambda)
            return evaluate(code, fn->locals, args, 1);
        if (!code->next)
            compile(code);
        require(code->index == 1, "predicate arity");
        auto bound = code->next->captures;
        auto frame = arena.allocate(bound);
        if (bound)
            frame[0] = args[0];
        if (bound > 1) {
            require(bound - 1 <= code->captures, "predicate capture");
            std::copy_n(fn->locals, bound - 1, frame + 1);
        }
        if (code->next->kind == expr_kind::App) {
            if (!code->next->next)
                compile(code->next);
            if (code->next->entry) {
                require(depth < 384, "depth");
                flet<unsigned> nested(depth, depth + 1);
                return direct(code->next, frame);
            }
        }
        return evaluate(code->next, frame);
    }

    Value *fold_list(bool all, Thunk *items, Thunk *predicate) {
        scope_rec_depth guard;
        for (;;) {
            if ((++folds & 1023) == 0) {
                require(folds < 1000000, "list budget");
                check_system("closed fold", true);
            }
            auto list = force(items);
            if (*list->head == rules.nil)
                return boolean(all);
            require(*list->head == rules.cons && list->ctor, "list");
            auto &ctor = list->ctor->constructor();
            require(ctor.get_nparams() == 1 && ctor.get_nfields() == 2, "list arity");
            auto answer = apply_one(predicate, list->fields + 1);
            if (truth(answer) != all)
                return answer;
            items = list->fields[2];
        }
    }

    Thunk *vector_chain(Thunk *tail, unsigned remaining) {
        for (;;) {
            auto code = tail->code;
            if (code->kind != expr_kind::App)
                return nullptr;
            if (!code->next)
                compile(code);
            if (code->args.size() != 4 || code->next->kind != expr_kind::Const ||
                !code->next->entry || code->next->entry->fast != Fast::Vector)
                return nullptr;
            if (--remaining == 0)
                return delay(code->args[1], tail->locals);
            tail = delay(code->args[0], tail->locals);
        }
    }

    Thunk *index_vector(Thunk **&args, unsigned n) {
        rules.verify(env, Fast::Vector);
        ++lookups;
        require(n >= 5, "vector args");
        auto index = force(args[4]);
        require(*index->head == rules.fin && index->ctor, "vector index");
        auto &ctor = index->ctor->constructor();
        require(ctor.get_nparams() == 1 && ctor.get_nfields() == 2, "Fin arity");
        auto literal = force(index->fields[1]);
        require(!literal->fields && is_nat_lit_ext(*literal->head), "Fin value");
        auto head = args[2];
        auto tail = args[3];
        auto length = args[1];
        args += 5;
        auto j = get_nat_val(*literal->head);
        if (j.is_zero())
            return head;
        // Repeatedly apply the verified successor equation on a visible
        // chain. If it ends early, retry the original single transition.
        if (j.is_small() && j.get_small_value() <= 128) {
            if (auto result = vector_chain(tail, j.get_small_value()))
                return result;
        }
        auto nat = nat_constructor(*literal->head);
        require(nat->fields, "successor");
        auto frame = arena.allocate(3);
        frame[0] = length;
        frame[1] = nat->fields[0];
        frame[2] = index->fields[2];
        if (!pred_code)
            pred_code = node(rules.predecessor);
        *--args = delay(pred_code, frame);
        return tail;
    }

    // Demand strict scalar arguments directly. On a memo miss their exact
    // source closures remain available for evaluation of the checked body.
    Value *strict(Code *code, Thunk **locals) {
        if (!code->captures || code->kind != expr_kind::App)
            return force(delay(code, locals));
        if (!code->next)
            compile(code);
        if (!code->entry)
            return force(delay(code, locals));
        scope_rec_depth guard;
        require(depth < 384, "strict depth");
        flet<unsigned> nested(depth, depth + 1);
        return direct(code, locals);
    }

    // Compiled arguments are in reverse application order. Every fast
    // selector first discharges its open equations in the same environment.
    Value *direct(Code *code, Thunk **locals) {
        if ((++steps & 1023) == 0) {
            check_system("closed direct", true);
            require(steps < 12000000, "fuel");
        }
        auto &entry = *code->entry;
#ifdef REDUCER_PROFILE
        ++entry.visits;
#endif
        if (entry.int_arity)
            return int_call(entry, nullptr, code, locals);
        auto &args = code->args;
        rules.verify(env, entry.fast);
        ++selects;
        auto op = entry.fast;
        if (op == Fast::All || op == Fast::Any) {
            require(args.size() == 3, "direct list");
            return fold_list(op == Fast::All, delay(args[1], locals), delay(args[0], locals));
        }
        require(args.size() == 2, "direct selector");
        if (op == Fast::Decide) {
            auto d = strict(args[0], locals);
            if (*d->head == rules.yes)
                return boolean(true);
            require(*d->head == rules.no, "decidable");
            return boolean(false);
        }
        require(op == Fast::And || op == Fast::Or, "selector");
        auto b = strict(args[1], locals);
        return truth(b) == (op == Fast::And) ? strict(args[0], locals) : b;
    }

    // All suspended environments reside in the arena. Pending arguments
    // are stack-local, with args[0] the next parameter to bind.
    Value *evaluate(Code *code, Thunk **locals, Thunk **initial = nullptr, unsigned count = 0) {
        require(depth < 384, "depth");
        flet<unsigned> nested(depth, depth + 1);
        Thunk *pending[128];
        Thunk **end = pending + 128;
        auto args = end - count;
        if (count)
            std::copy_n(initial, count, args);
        for (;;) {
            if ((++steps & 1023) == 0) {
                check_system("closed reflection", true);
                require(steps < 12000000, "fuel");
            }
            expr const &e = *code->source;
            Thunk *resume = nullptr;
            switch (code->kind) {
            case expr_kind::App:
                if (!code->next)
                    compile(code);
                if (code->entry && args == end)
                    return direct(code, locals);
                require(code->args.size() <= size_t(args - pending), "pending args");
                for (auto arg : code->args)
                    *--args = delay(arg, locals);
                code = code->next;
                continue;
            case expr_kind::Lambda: {
                if (!code->next)
                    compile(code);
                auto n = code->index;
                require(size_t(end - args) >= n, "lambda");
                auto bound = code->next->captures;
                auto frame = arena.allocate(bound);
                for (unsigned i = 0; i < std::min(n, bound); ++i)
                    frame[i] = args[n - 1 - i];
                if (bound > n) {
                    require(bound - n <= code->captures, "lambda captures");
                    std::copy_n(locals, bound - n, frame + n);
                }
                args += n;
                locals = frame;
                code = code->next;
                continue;
            }
            case expr_kind::Let: {
                if (!code->next)
                    compile(code);
                auto bound = code->next->captures;
                auto frame = arena.allocate(bound);
                if (bound)
                    frame[0] = delay(code->args[0], locals);
                if (bound > 1) {
                    require(bound - 1 <= code->captures, "let captures");
                    std::copy_n(locals, bound - 1, frame + 1);
                }
                locals = frame;
                code = code->next;
                continue;
            }
            case expr_kind::BVar:
                resume = locals[code->index];
                break;
            case expr_kind::Lit:
                require(args == end && is_nat_lit(e), "literal");
                return arena.make<Value>(&e, nullptr, nullptr);
            case expr_kind::Const: {
                if (!code->entry)
                    code->entry = constant(e);
                auto &entry = *code->entry;
#ifdef REDUCER_PROFILE
                ++entry.visits;
#endif
                auto n = static_cast<unsigned>(end - args);
                if (entry.fast == Fast::Vector) {
                    resume = index_vector(args, n);
                    break;
                }
                if (entry.nat_arity && n) {
                    require(n == entry.nat_arity, "nat args");
                    return number(e, args, n);
                }
                if (entry.body) {
                    if (!entry.definition)
                        entry.definition = node(*entry.body);
                    if (entry.int_arity && n == entry.int_arity) {
                        if (auto result = int_call(entry, args))
                            return result;
                    } else if (entry.memo_arity && n == entry.memo_arity)
                        return cached(entry, args, n);
                    code = entry.definition;
                } else if (entry.info.is_recursor()) {
                    code = reduce_rec(entry, args, pending, end);
                } else {
                    return construct(entry, e, args, n);
                }
                require(!code->captures, "closed body");
                locals = nullptr;
                continue;
            }
            case expr_kind::Proj: {
                if (!code->next)
                    compile(code);
                Value *value = force(delay(code->next, locals));
                require(value->ctor, "projection");
                auto const &ctor = value->ctor->constructor();
                require(ctor.get_induct() == proj_sname(e) && code->index < ctor.get_nfields(),
                        "structure");
                resume = value->fields[ctor.get_nparams() + code->index];
                break;
            }
            default:
                throw Unsupported{"other"};
            }
            if (args == end)
                return force(resume);
            code = resume->code;
            locals = resume->locals;
        }
    }
  public:
    Machine(environment const &env, Primitive a) : env(env), primitive(a) {
        entries.reserve(256);
        program.reserve(2048);
    }
    bool reduces_to_true(expr const &e) {
        try {
#ifdef NEED_STATS
            if (is_constant(get_app_fn(e)))
                fprintf(stderr, "candidate: %s\n",
                        (sstream() << const_name(get_app_fn(e))).str().c_str());
#endif
            auto v = evaluate(node(e), nullptr);
#ifdef NEED_STATS
#ifdef REDUCER_PROFILE
            for (auto const &[key, entry] : entries)
                if (entry.visits >= 10)
                    fprintf(stderr, "%u %s\n", entry.visits, (sstream() << entry.info.get_name()).str().c_str());
#endif
            fprintf(stderr, "folds=%zu selects=%zu lookups=%zu\n", folds, selects, lookups);
            fprintf(stderr, "generic hits=%zu misses=%zu program=%zu rewrites=%zu\n", reused, fresh, program.size(), rewrites);
            fprintf(stderr, "int hits=%zu misses=%zu\n", hits, misses);
            fprintf(stderr, "done steps=%zu nat=%zu bytes=%zu\n", steps, ops, arena.used());
#endif
            return !v->fields && is_constant(*v->head, *g_bool_true) && is_nil(const_levels(*v->head));
        } catch (Unsupported const &u) {
#ifdef NEED_STATS
            fprintf(stderr, "fallback %s steps=%zu nat=%zu bytes=%zu\n", u.reason, steps, ops,
                    arena.used());
#endif
            return false;
        }
    }
};
} // namespace need
