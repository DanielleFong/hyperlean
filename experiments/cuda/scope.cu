// Advisory scope-certificate audit for web/pack.rs. No proof verdicts.
#include <cuda_runtime.h>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <limits>
#include <vector>

using Clock = std::chrono::steady_clock;
using u32 = unsigned;
struct Row { u32 tag, a, b, c, loose; };
static_assert(sizeof(Row) == 20);
struct Failures { u32 count, first; };
constexpr u32 none = std::numeric_limits<u32>::max();

static double since(Clock::time_point start) {
    return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

static void check(cudaError_t status) {
    if (status == cudaSuccess) return;
    std::fprintf(stderr, "CUDA: %s\n", cudaGetErrorString(status));
    std::exit(2);
}

__host__ __device__ u32 under_binder(u32 range) {
    return range ? range - 1 : 0;
}

// Each child must precede its parent. This turns a global range computation
// into local equations that can all be checked at once.
__host__ __device__ bool valid(const Row *rows, u32 i, u32 nodes) {
    const auto [tag, a, b, c, loose] = rows[i];
    if (i >= nodes)
        return tag == 6 && a < nodes && !b && !c && !loose && !rows[a].loose;

    switch (tag) {
        case 0: return !a && !b && !c && !loose;
        case 1: return a != none && !b && !c && loose == a + 1;
        case 2: return a < i && b < i && !c &&
                       loose == max(rows[a].loose, rows[b].loose);
        case 3: return a < i && b < i && !c &&
                       loose == max(rows[a].loose, under_binder(rows[b].loose));
        case 4: return a < i && b < i && c < i &&
                       loose == max(max(rows[a].loose, rows[b].loose),
                                    under_binder(rows[c].loose));
        case 5: return a < i && !b && !c && loose == rows[a].loose;
        default: return false;
    }
}

__global__ void audit(const Row *rows, u32 n, u32 nodes, Failures *errors) {
    const u32 i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n || valid(rows, i, nodes)) return;
    atomicAdd(&errors->count, 1u);
    atomicMin(&errors->first, i);
}

static Failures cpu(const Row *rows, u32 n, u32 nodes, int threads) {
    u32 count = 0, first = none;
    #pragma omp parallel for num_threads(threads) schedule(static) reduction(+:count) reduction(min:first)
    for (u32 i = 0; i < n; ++i) {
        if (valid(rows, i, nodes)) continue;
        ++count;
        first = std::min(first, i);
    }
    return {count, first};
}

static bool same(Failures a, Failures b) {
    return a.count == b.count && a.first == b.first;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const auto begin = Clock::now();
    std::ifstream input(argv[1], std::ios::binary | std::ios::ate);
    const auto bytes = input.tellg();
    if (bytes <= 0 || bytes > 2147483648LL || bytes % sizeof(Row)) return 2;
    const u32 n = bytes / sizeof(Row);
    std::vector<Row> rows(n);
    if (!input.seekg(0).read(reinterpret_cast<char *>(rows.data()), bytes)) return 2;
    u32 nodes = n;
    while (nodes && rows[nodes-1].tag == 6) --nodes;
    if (!nodes || nodes == n) return 2;
    const double read_ms = since(begin);

    auto start = Clock::now();
    cudaDeviceProp device{};
    check(cudaGetDeviceProperties(&device, 0));
    int least, greatest;
    check(cudaDeviceGetStreamPriorityRange(&least, &greatest));
    cudaStream_t stream;
    check(cudaStreamCreateWithPriority(&stream, cudaStreamNonBlocking, least));
    Row *table;
    Failures *errors;
    check(cudaMalloc(&table, bytes));
    check(cudaMalloc(&errors, sizeof(Failures)));
    const double setup_ms = since(start);

    start = Clock::now();
    check(cudaMemcpyAsync(table, rows.data(), bytes, cudaMemcpyHostToDevice, stream));
    check(cudaStreamSynchronize(stream));
    const double upload_ms = since(start);
    Failures observed[3];
    double warm_ms[3], kernel_ms[3], readback_ms[3];
    for (int run = 0; run < 3; ++run) {
        const auto resident = Clock::now();
        check(cudaMemsetAsync(&errors->count, 0, sizeof(u32), stream));
        check(cudaMemsetAsync(&errors->first, 255, sizeof(u32), stream));
        check(cudaStreamSynchronize(stream));
        start = Clock::now();
        audit<<<(n+255)/256, 256, 0, stream>>>(table, n, nodes, errors);
        check(cudaGetLastError());
        check(cudaStreamSynchronize(stream));
        kernel_ms[run] = since(start);
        start = Clock::now();
        check(cudaMemcpyAsync(&observed[run], errors, sizeof(Failures), cudaMemcpyDeviceToHost, stream));
        check(cudaStreamSynchronize(stream));
        readback_ms[run] = since(start);
        warm_ms[run] = since(resident);
    }
    check(cudaFree(errors));
    check(cudaFree(table));
    check(cudaStreamDestroy(stream));

    start = Clock::now();
    const auto expected = cpu(rows.data(), n, nodes, 1);
    const double serial_ms = since(start);
    start = Clock::now();
    const auto parallel = cpu(rows.data(), n, nodes, 8);
    const double parallel_ms = since(start);
    if (!same(expected, parallel)) return 3;
    for (auto result : observed)
        if (!same(expected, result)) return 3;

    std::printf(R"({"device":"%s","priority":%d,"nodes":%u,"roots":%u,"errors":%u,"first":%lld,"agree":true,)",
                device.name, least, nodes, n-nodes, expected.count, expected.count ? (long long)expected.first : -1LL);
    std::printf(R"("read_ms":%.4f,"setup_ms":%.4f,"upload_ms":%.4f,"cpu1_ms":%.4f,"cpu8_ms":%.4f,)",
                read_ms, setup_ms, upload_ms, serial_ms, parallel_ms);
    std::printf(R"("kernel_sync_ms":[%.4f,%.4f,%.4f],"readback_ms":[%.4f,%.4f,%.4f],"resident_ms":[%.4f,%.4f,%.4f]})" "\n",
                kernel_ms[0], kernel_ms[1], kernel_ms[2], readback_ms[0], readback_ms[1], readback_ms[2],
                warm_ms[0], warm_ms[1], warm_ms[2]);
    return expected.count ? 1 : 0;
}
