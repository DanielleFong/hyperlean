// CUDA and CPU replay of a common bounded candidate search. No proof verdicts.
// Compile on a CUDA host with nvcc -std=c++17 -O3 -arch=native Probe.cu -o probe
#include "Row.cuh"

__global__ void search(const Row *input, U *answer, U size) {
    U i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= size) return;
    const Row &r = input[i];
    U first = 6;
    #pragma unroll
    for (int j = 5; j >= 0; --j) if (r.key == r.slot[j]) first = j;
    answer[i] = first < r.count ? first : 6;
}

// Transpose into contiguous columns for coalesced warp reads.
// Include this transformation in cold-path measurements.
__global__ void transpose(const Row *input, Key *cols, U size) {
    U i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= size) return;
    const Row &r = input[i];
    cols[i] = r.key;
    #pragma unroll
    for (U j = 0; j < 6; ++j) cols[(1+j)*size+i] = r.slot[j];
    cols[7*size+i] = r.count;
}

__global__ void tiled(const Key *cols, U *answer, U size) {
    U i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= size) return;
    U first = 6;
    #pragma unroll
    for (int j = 5; j >= 0; --j) if (cols[i] == cols[(1+j)*size+i]) first = j;
    answer[i] = first < cols[7*size+i] ? first : 6;
}

static void run(const char *path) {
    std::ifstream f(path, std::ios::binary | std::ios::ate);
    auto bytes = f.tellg();
    if (bytes <= 0 || bytes > 64*1024*1024 || bytes % sizeof(Row))
        throw std::runtime_error("bad trace size");
    U n = bytes / sizeof(Row);
    std::vector<Row> rows(n);
    std::vector<U> got(n), expected(n);
    f.seekg(0);
    if (!f.read(reinterpret_cast<char*>(rows.data()),bytes)) throw std::runtime_error("short read");
    U hits = 0;
    for (const Row &r : rows) {
        if (r.count > 6 || r.oracle != reference(r)) throw std::runtime_error("invalid trace");
        hits += r.oracle < 6;
    }

    auto t = Clock::now();
    cudaDeviceProp device;
    int gpu, low, high;
    check(cudaGetDevice(&gpu));
    check(cudaGetDeviceProperties(&device, gpu));
    check(cudaDeviceGetStreamPriorityRange(&low, &high));
    cudaStream_t stream;
    check(cudaStreamCreateWithPriority(&stream,cudaStreamNonBlocking,low));
    Row *input;
    U *output;
    Key *columns;
    check(cudaMalloc(&input,n*sizeof(Row)));
    check(cudaMalloc(&columns,n*sizeof(Row)));
    check(cudaMalloc(&output,n*sizeof(U)));
    auto setup = elapsed(t);
    t = Clock::now();
    check(cudaMemcpyAsync(input,rows.data(),bytes,cudaMemcpyHostToDevice,stream));
    check(cudaStreamSynchronize(stream));
    auto upload = elapsed(t);
    U blocks = (n+255)/256;
    t = Clock::now();
    transpose<<<blocks,256,0,stream>>>(input,columns,n);
    check(cudaGetLastError());
    check(cudaStreamSynchronize(stream));
    auto arrange = elapsed(t);
    std::cout << "{\"device\":\"" << device.name << "\",\"rows\":" << n
              << ",\"hits\":" << hits << ",\"setupNs\":" << setup
              << ",\"uploadNs\":" << upload << ",\"transposeNs\":" << arrange
              << ",\"trials\":[";
    for (int trial = -2; trial < 21; ++trial) {
        t = Clock::now();
        for (U i=0; i<n; ++i) expected[i]=reference(rows[i]);
        auto cpu = elapsed(t);
        if (trial >= 0) {
            if (trial) std::cout << ",";
            std::cout << "{\"cpuNs\":" << cpu;
        }
        for (int k=0; k<2; ++k) {
            bool useColumns = (trial+k)%2 != 0;
            check(cudaMemsetAsync(output,0xff,n*sizeof(U),stream));
            check(cudaStreamSynchronize(stream));
            t = Clock::now();
            if (useColumns) tiled<<<blocks,256,0,stream>>>(columns,output,n);
            else search<<<blocks,256,0,stream>>>(input,output,n);
            check(cudaGetLastError());
            check(cudaStreamSynchronize(stream));
            auto kernel = elapsed(t);
            check(cudaMemcpyAsync(got.data(),output,n*sizeof(U),cudaMemcpyDeviceToHost,stream));
            check(cudaStreamSynchronize(stream));
            auto total = elapsed(t);
            if (got != expected) throw std::runtime_error("candidate mismatch");
            if (trial >= 0) {
                std::cout << (useColumns ? ",\"columns\"" : ",\"rows\"")
                          << ":{\"residentNs\":" << kernel << ",\"readbackTotalNs\":" << total << "}";
            }
        }
        if (trial >= 0) std::cout << "}";
    }
    U poison = std::min(n,128u);
    for (U i=0; i<poison; ++i) got[i]=(got[i]+1)%7;
    U rejected = 0;
    for (U i=0; i<n; ++i) rejected += got[i]!=expected[i];
    if (rejected != poison) throw std::runtime_error("fault detection failed");
    std::cout << "],\"rejected\":" << rejected << "}\n";
    check(cudaFree(output));
    check(cudaFree(columns));
    check(cudaFree(input));
    check(cudaStreamDestroy(stream));
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    try { run(argv[1]); }
    catch (const std::exception &e) { std::cerr << e.what() << '\n'; return 1; }
    return 0;
}
