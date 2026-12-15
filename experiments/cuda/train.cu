// Exhaustive decision-stump fitting on measured reduction costs.
// Host enumerates cut points. One CUDA warp scores each legal partition.
#include <cuda_runtime.h>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <vector>

using Clock = std::chrono::steady_clock;
using u32 = unsigned;
using u64 = unsigned long long;
struct Row { u32 feature[8], cost[4]; };
struct Split { u32 feature, threshold; };
struct Result { u32 left_count, le, gt; u64 left[4], right[4], cost; };
static_assert(sizeof(Row) == 48);

static double since(Clock::time_point start) {
    return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

static void check(cudaError_t status) {
    if (status == cudaSuccess) return;
    std::fprintf(stderr, "CUDA: %s\n", cudaGetErrorString(status));
    std::exit(2);
}

__global__ void fit(const Row *rows, u32 n, const Split *cuts, u32 count, Result *results) {
    const u32 lane = threadIdx.x % 32;
    const u32 split = (blockIdx.x * blockDim.x + threadIdx.x) / 32;
    if (split >= count) return;
    const Split cut = cuts[split];
    Result r{};
    for (u32 i = lane; i < n; i += 32) {
        const Row &row = rows[i];
        const bool left = row.feature[cut.feature] <= cut.threshold;
        r.left_count += left;
        #pragma unroll
        for (int a = 0; a < 4; ++a) {
            r.left[a] += left ? row.cost[a] : 0;
            r.right[a] += left ? 0 : row.cost[a];
        }
    }
    for (int stride = 16; stride; stride /= 2) {
        r.left_count += __shfl_down_sync(0xffffffff, r.left_count, stride);
        #pragma unroll
        for (int a = 0; a < 4; ++a) {
            r.left[a] += __shfl_down_sync(0xffffffff, r.left[a], stride);
            r.right[a] += __shfl_down_sync(0xffffffff, r.right[a], stride);
        }
    }
    if (lane) return;
    for (int a = 1; a < 4; ++a) {
        if (r.left[a] < r.left[r.le]) r.le = a;
        if (r.right[a] < r.right[r.gt]) r.gt = a;
    }
    r.cost = r.left[r.le] + r.right[r.gt];
    results[split] = r;
}

// Sorted prefix costs form an independent O(8 n log n) CPU reference.
static void reference(const std::vector<Row> &rows, std::vector<Split> &cuts,
                      std::vector<Result> &expected) {
    std::vector<u32> order(rows.size());
    std::iota(order.begin(), order.end(), 0);
    for (u32 f = 0; f < 8; ++f) {
        auto value = [&](u32 i) { return rows[i].feature[f]; };
        std::sort(order.begin(), order.end(), [&](u32 x, u32 y) { return value(x) < value(y); });
        Result r{};
        for (const auto &row : rows)
            for (int a = 0; a < 4; ++a) r.right[a] += row.cost[a];
        for (u32 i = 0; i + 16 < rows.size(); ++i) {
            const auto &row = rows[order[i]];
            ++r.left_count;
            for (int a = 0; a < 4; ++a) {
                r.left[a] += row.cost[a];
                r.right[a] -= row.cost[a];
            }
            if (r.left_count < 16 || value(order[i]) == value(order[i+1])) continue;
            r.le = std::min_element(r.left, r.left+4) - r.left;
            r.gt = std::min_element(r.right, r.right+4) - r.right;
            r.cost = r.left[r.le] + r.right[r.gt];
            cuts.push_back({f, value(order[i])});
            expected.push_back(r);
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1], std::ios::binary);
    u32 n;
    if (!input.read(reinterpret_cast<char *>(&n), 4) || n < 32 || n > 100000) return 2;
    std::vector<Row> rows(n);
    if (!input.read(reinterpret_cast<char *>(rows.data()), n * sizeof(Row)) || input.peek() != EOF) return 2;
    u64 stock = 0;
    for (const auto &row : rows) {
        for (u32 c : row.cost) if (c > 1000000) return 2;
        stock += row.cost[0];
    }
    std::vector<Split> cuts;
    std::vector<Result> expected;
    auto start = Clock::now();
    reference(rows, cuts, expected);
    const double cpu_ms = since(start);
    const u32 m = cuts.size();
    if (!m || u64(m) * n > 1000000000ULL) return 2;
    std::vector<Result> observed(m);

    start = Clock::now();
    cudaDeviceProp device{};
    check(cudaGetDeviceProperties(&device, 0));
    int least, greatest;
    check(cudaDeviceGetStreamPriorityRange(&least, &greatest));
    cudaStream_t stream;
    check(cudaStreamCreateWithPriority(&stream, cudaStreamNonBlocking, least));
    Row *table;
    Split *splits;
    Result *results;
    check(cudaMalloc(&table, n * sizeof(Row)));
    check(cudaMalloc(&splits, m * sizeof(Split)));
    check(cudaMalloc(&results, m * sizeof(Result)));
    const double setup_ms = since(start);

    start = Clock::now();
    check(cudaMemcpyAsync(table, rows.data(), n * sizeof(Row), cudaMemcpyHostToDevice, stream));
    check(cudaMemcpyAsync(splits, cuts.data(), m * sizeof(Split), cudaMemcpyHostToDevice, stream));
    check(cudaStreamSynchronize(stream));
    const double upload_ms = since(start);
    double kernel_ms[3], readback_ms[3];
    for (int run = 0; run < 3; ++run) {
        start = Clock::now();
        fit<<<(m+7)/8, 256, 0, stream>>>(table, n, splits, m, results);
        check(cudaGetLastError());
        check(cudaStreamSynchronize(stream));
        kernel_ms[run] = since(start);
        start = Clock::now();
        check(cudaMemcpyAsync(observed.data(), results, m * sizeof(Result), cudaMemcpyDeviceToHost, stream));
        check(cudaStreamSynchronize(stream));
        readback_ms[run] = since(start);
        for (u32 i = 0; i < m; ++i) {
            const auto &x = expected[i], &y = observed[i];
            if (x.left_count != y.left_count || x.le != y.le || x.gt != y.gt || x.cost != y.cost) return 3;
            for (int a = 0; a < 4; ++a)
                if (x.left[a] != y.left[a] || x.right[a] != y.right[a]) return 3;
        }
    }
    check(cudaFree(results));
    check(cudaFree(splits));
    check(cudaFree(table));
    check(cudaStreamDestroy(stream));

    u32 best = 0;
    for (u32 i = 1; i < m; ++i)
        if (observed[i].cost < observed[best].cost) best = i;
    const auto &r = observed[best];
    std::printf(R"({"device":"%s","priority":%d,"rows":%u,"splits":%u,"agree":true,)",
                device.name, least, n, m);
    std::printf(R"("best":[%u,%u,%u,%u],"left_count":%u,"stock_ticks":%llu,"best_ticks":%llu,)",
                cuts[best].feature, cuts[best].threshold, r.le, r.gt, r.left_count, stock, r.cost);
    std::printf(R"("cpu1_ms":%.4f,"setup_ms":%.4f,"upload_ms":%.4f,)", cpu_ms, setup_ms, upload_ms);
    std::printf(R"("kernel_sync_ms":[%.4f,%.4f,%.4f],"readback_ms":[%.4f,%.4f,%.4f]})" "\n",
                kernel_ms[0], kernel_ms[1], kernel_ms[2], readback_ms[0], readback_ms[1], readback_ms[2]);
}
