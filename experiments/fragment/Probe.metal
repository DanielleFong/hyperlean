#include <metal_stdlib>
using namespace metal;

// A lane proposes the first matching key index (6 = miss). Every
// candidate still needs the typed node and cursor comparison in Lean.
struct Query {
    uint2 key;
    uint2 candidates[6];
    uint count;
    uint reference;
};

kernel void route(device const Query *rows [[buffer(0)]],
                  device uint *out [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) {
    uint slot = 6;
    for (uint j = 0; j < min(rows[i].count, 6u); ++j) {
        if (all(rows[i].key == rows[i].candidates[j])) {
            slot = j;
            break;
        }
    }
    out[i] = slot;
}
