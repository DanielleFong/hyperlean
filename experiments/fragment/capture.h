// Instrumented arm only. Collect a bounded, anonymized snapshot of real
// short-page probes, without recording an expression pointer or proof.
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

enum { samples = 262144, capacity = 6 };
typedef struct { uint64_t key, slots[capacity]; uint32_t count, first; } query;
_Static_assert(sizeof(query)==64, "Metal row layout");
static query rows[samples];
static atomic_uint used;
static uint64_t salt;
__attribute__((constructor)) static void init_trace(void) {
    arc4random_buf(&salt, sizeof salt);
}
static uint64_t token(uint64_t x) {
    // Bijective relabeling within the process. Zero padding isn't probed.
    x ^= salt;
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}
static void record_query(lean_object *key, lean_object *page) {
    if (atomic_load_explicit(&used,memory_order_relaxed)>=samples ||
        !lean_is_scalar(key) || lean_obj_tag(page)!=1) return;
    query row={ .key=token((uintptr_t)key), .first=capacity };
    while (lean_obj_tag(page)==1 && row.count<capacity) {
        lean_object *word=lean_ctor_get(page,0);
        if (!lean_is_scalar(word)) return;
        if (row.first==capacity && key==word) row.first=row.count;
        row.slots[row.count++]=token((uintptr_t)word);
        page=lean_ctor_get(page,4);
    }
    if (lean_obj_tag(page)!=0) return;
    unsigned i=atomic_fetch_add_explicit(&used,1,memory_order_relaxed);
    if (i<samples) rows[i]=row;
}
__attribute__((destructor)) static void finish_trace(void) {
    unsigned n=atomic_load(&used);
    if (n>samples) n=samples;
    const char *file=getenv("HYPERLEAN_CAPTURE");
    if (!file || n==0) return;
    FILE *out=fopen(file,"wb");
    if(!out || fwrite(rows,sizeof(query),n,out)!=n || fclose(out)) abort();
}
