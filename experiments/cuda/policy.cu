// Score a fixed reduction-order decision list. This never checks a theorem.
#include <cuda_runtime.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <vector>

using Clock = std::chrono::steady_clock;
using u32 = unsigned;
struct Features { u32 x[8]; };
struct Rule { u32 feature, threshold, le, gt; };
struct Policy { u32 count; Rule rules[16]; };
static_assert(sizeof(Features) == 32 && sizeof(Rule) == 16);

static double since(Clock::time_point start) {
    return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

static void check(cudaError_t status) {
    if (status == cudaSuccess) return;
    std::fprintf(stderr, "CUDA: %s\n", cudaGetErrorString(status));
    std::exit(2);
}

__host__ __device__ u32 choose(const Policy &policy, const Features &features) {
    for (u32 j = 0; j < policy.count; ++j) {
        const Rule &rule = policy.rules[j];
        const u32 action = features.x[rule.feature] <= rule.threshold ? rule.le : rule.gt;
        if (action != 4) return action;
    }
    return 0;
}

__global__ void score(Policy policy, const Features *rows, u32 *actions, u32 n) {
    const u32 i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) actions[i] = choose(policy, rows[i]);
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    auto start = Clock::now();
    std::ifstream input(argv[1], std::ios::binary | std::ios::ate);
    const auto bytes = input.tellg();
    if (bytes < 8 || bytes > 2147483648LL) return 2;
    input.seekg(0);
    auto read = [&](auto *ptr, size_t count) {
        if (!input.read(reinterpret_cast<char *>(ptr), count * sizeof(*ptr))) std::exit(2);
    };
    Policy policy{};
    u32 n;
    read(&policy.count, 1);
    read(&n, 1);
    if (policy.count > 16 || !n || bytes != 8LL + 16LL * policy.count + 36LL * n) return 2;
    read(policy.rules, policy.count);
    for (u32 i = 0; i < policy.count; ++i) {
        const auto rule = policy.rules[i];
        if (rule.feature >= 8 || rule.le > 4 || rule.gt > 4) return 2;
    }
    std::vector<Features> rows(n);
    std::vector<u32> expected(n), observed(n);
    read(rows.data(), n);
    read(expected.data(), n);
    const double read_ms = since(start);

    start = Clock::now();
    for (u32 i = 0; i < n; ++i) observed[i] = choose(policy, rows[i]);
    const double serial_ms = since(start);
    if (observed != expected) return 3;
    u32 counts[4]{};
    for (u32 value : observed) ++counts[value];

    start = Clock::now();
    cudaDeviceProp device{};
    check(cudaGetDeviceProperties(&device, 0));
    int least, greatest;
    check(cudaDeviceGetStreamPriorityRange(&least, &greatest));
    cudaStream_t stream;
    check(cudaStreamCreateWithPriority(&stream, cudaStreamNonBlocking, least));
    Features *table;
    u32 *actions;
    check(cudaMalloc(&table, n * sizeof(Features)));
    check(cudaMalloc(&actions, n * sizeof(u32)));
    const double setup_ms = since(start);

    start = Clock::now();
    check(cudaMemcpyAsync(table, rows.data(), n * sizeof(Features), cudaMemcpyHostToDevice, stream));
    check(cudaStreamSynchronize(stream));
    const double upload_ms = since(start);
    double kernel_ms[3], readback_ms[3];
    for (int run = 0; run < 3; ++run) {
        start = Clock::now();
        score<<<(n+255)/256, 256, 0, stream>>>(policy, table, actions, n);
        check(cudaGetLastError());
        check(cudaStreamSynchronize(stream));
        kernel_ms[run] = since(start);
        start = Clock::now();
        check(cudaMemcpyAsync(observed.data(), actions, n * sizeof(u32), cudaMemcpyDeviceToHost, stream));
        check(cudaStreamSynchronize(stream));
        readback_ms[run] = since(start);
        if (observed != expected) return 3;
    }
    check(cudaFree(actions));
    check(cudaFree(table));
    check(cudaStreamDestroy(stream));

    std::printf(R"({"device":"%s","priority":%d,"rows":%u,"rules":%u,"counts":[%u,%u,%u,%u],"agree":true,)",
                device.name, least, n, policy.count, counts[0], counts[1], counts[2], counts[3]);
    std::printf(R"("read_ms":%.4f,"cpu1_ms":%.4f,"setup_ms":%.4f,"upload_ms":%.4f,)",
                read_ms, serial_ms, setup_ms, upload_ms);
    std::printf(R"("kernel_sync_ms":[%.4f,%.4f,%.4f],"readback_ms":[%.4f,%.4f,%.4f]})" "\n",
                kernel_ms[0], kernel_ms[1], kernel_ms[2], readback_ms[0], readback_ms[1], readback_ms[2]);
}
