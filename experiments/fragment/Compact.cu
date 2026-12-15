// nvcc -std=c++17 -O3 -arch=native -Xcompiler=-mavx2 Compact.cu -o compact
#include "Row.cuh"
#include <unordered_map>
#ifdef __AVX2__
#include <immintrin.h>
#endif

// One 32-byte row. An ID denotes a packed key, never a term or a proof.
// Slot count is preserved. The reference answer is absent from this packet.
struct alignas(32) Small { U key, slot[6], count; };
static_assert(sizeof(Small) == 32);

static uint8_t simd(const Small &r) {
#ifdef __AVX2__
    auto packet = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(&r));
    auto key = _mm256_set1_epi32(r.key);
    auto equal = _mm256_cmpeq_epi32(key,packet);
    U mask = _mm256_movemask_ps(_mm256_castsi256_ps(equal));
    // Lane 0 is the query, lane 7 the count. Use bit 6 as a miss sentinel.
    U first = __builtin_ctz(((mask >> 1) & 63u) | 64u);
#else
    U first = 6;
    for (int j = 5; j >= 0; --j) if (r.key == r.slot[j]) first = j;
#endif
    return first < r.count ? first : 6;
}

__global__ void compactSearch(const Small *rows, uint8_t *out, U size) {
    U i = blockIdx.x*blockDim.x + threadIdx.x;
    if (i >= size) return;
    const Small &r = rows[i];
    U first=6;
    #pragma unroll
    for (int j=5; j>=0; --j) {
        U next;
        asm("{ .reg .pred p; setp.eq.u32 p,%1,%2; selp.u32 %0,%3,%4,p; }"
            : "=r"(next) : "r"(r.key), "r"(r.slot[j]), "r"(j), "r"(first));
        first=next;
    }
    out[i] = first < r.count ? first : 6;
}

static size_t intern(const std::vector<Row> &rows, std::vector<Small> &small) {
    std::unordered_map<Key,U> ids;
    ids.reserve(rows.size());
    auto id = [&](Key k) {
        return ids.try_emplace(k,static_cast<U>(ids.size()+1)).first->second;
    };
    for (size_t i=0; i<rows.size(); ++i) {
        const Row &r = rows[i];
        Small &s = small[i];
        s.key = id(r.key);
        s.count = r.count;
        for (U j=0; j<r.count; ++j) s.slot[j]=id(r.slot[j]);
    }
    return ids.size();
}

static void compactRun(const char *path) {
    std::ifstream f(path, std::ios::binary | std::ios::ate);
    auto bytes = f.tellg();
    if (bytes<=0 || bytes>64*1024*1024 || bytes%sizeof(Row)) throw std::runtime_error("size");
    U n=bytes/sizeof(Row);
    std::vector<Row> rows(n);
    f.seekg(0);
    if (!f.read(reinterpret_cast<char*>(rows.data()),bytes)) throw std::runtime_error("read");
    U hits=0;
    for (const Row &r:rows) {
        if (r.count>6 || reference(r)!=r.oracle) throw std::runtime_error("invalid trace");
        hits += r.oracle<6;
    }
    auto t=Clock::now();
    std::vector<Small> small(n);
    size_t distinct=intern(rows,small);
    auto packed=elapsed(t);
    // Verify that key equality was both preserved and reflected for every slot.
    for (U i=0; i<n; ++i)
        for (U j=0; j<rows[i].count; ++j)
            if ((rows[i].key==rows[i].slot[j]) != (small[i].key==small[i].slot[j]))
                throw std::runtime_error("bad interning");
    std::vector<uint8_t> cpu(n), gpu(n);
    t=Clock::now();
    int low,high,id;
    cudaStream_t stream;
    cudaDeviceProp device;
    check(cudaGetDevice(&id));
    check(cudaGetDeviceProperties(&device,id));
    check(cudaDeviceGetStreamPriorityRange(&low,&high));
    check(cudaStreamCreateWithPriority(&stream,cudaStreamNonBlocking,low));
    Small *input;
    uint8_t *out;
    check(cudaMalloc(&input,n*sizeof(Small)));
    check(cudaMalloc(&out,n));
    auto setup=elapsed(t);
    t=Clock::now();
    check(cudaMemcpyAsync(input,small.data(),n*sizeof(Small),cudaMemcpyHostToDevice,stream));
    check(cudaStreamSynchronize(stream));
    auto upload=elapsed(t);
    std::cout << "{\"device\":\"" << device.name << "\",\"rows\":" << n << ",\"hits\":" << hits
              << ",\"ids\":" << distinct << ",\"packNs\":" << packed << ",\"setupNs\":" << setup
              << ",\"uploadNs\":" << upload << ",\"trials\":[";
    for (int trial=-2; trial<21; ++trial) {
        t=Clock::now();
        for (U i=0; i<n; ++i) cpu[i]=simd(small[i]);
        auto cpuNs=elapsed(t);
        check(cudaMemsetAsync(out,0xff,n,stream));
        check(cudaStreamSynchronize(stream));
        t=Clock::now();
        compactSearch<<<(n+255)/256,256,0,stream>>>(input,out,n);
        check(cudaGetLastError());
        check(cudaStreamSynchronize(stream));
        auto resident=elapsed(t);
        check(cudaMemcpyAsync(gpu.data(),out,n,cudaMemcpyDeviceToHost,stream));
        check(cudaStreamSynchronize(stream));
        auto total=elapsed(t);
        for (U i=0; i<n; ++i)
            if (cpu[i]!=rows[i].oracle || gpu[i]!=cpu[i]) throw std::runtime_error("wrong slot");
        if (trial>=0) {
            if (trial) std::cout << ",";
            std::cout << "{\"cpuNs\":" << cpuNs << ",\"residentNs\":" << resident
                      << ",\"readbackTotalNs\":" << total << "}";
        }
    }
    U poison=std::min(n,128u), rejected=0;
    for(U i=0;i<poison;++i) gpu[i]=(gpu[i]+1)%7;
    for(U i=0;i<n;++i) rejected += gpu[i]!=cpu[i];
    if(rejected!=poison) throw std::runtime_error("bad comparison");
    std::cout << "],\"rejected\":" << rejected << "}\n";
    check(cudaFree(out));
    check(cudaFree(input));
    check(cudaStreamDestroy(stream));
}
int main(int argc, char **argv) {
    if (argc!=2) return 2;
    try { compactRun(argv[1]); }
    catch (const std::exception &e) { std::cerr << e.what() << '\n'; return 1; }
    return 0;
}
