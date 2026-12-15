#pragma once
#include <cuda_runtime.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using Clock = std::chrono::steady_clock;
using U = uint32_t;
using Key = uint64_t;
struct Row { Key key, slot[6]; U count, oracle; };
static_assert(sizeof(Row) == 64);

static void check(cudaError_t code) {
    if (code != cudaSuccess) throw std::runtime_error(cudaGetErrorString(code));
}
static auto elapsed(Clock::time_point start) {
    return std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now()-start).count();
}

static U reference(const Row &r) {
    for (U j = 0; j < r.count; ++j) if (r.key == r.slot[j]) return j;
    return 6;
}
