// void hl_batch(const Query *rows, size_t n, uint32_t *out)
// 64-byte immutable row: key, 6 candidate keys, uint32 count, uint32 oracle.
// The oracle at +60 is never read. Missing = 6. No data-dependent branch.
.text
.p2align 4
.globl _hl_batch
_hl_batch:
    cbz x1, Lend
    mov w12, #1
    mov w13, #2
    mov w14, #3
    mov w15, #4
    mov w16, #5
    mov w17, #6
Lrow:
    ldp x3, x4, [x0]
    ldp x5, x6, [x0, #16]
    ldp x7, x8, [x0, #32]
    ldr x9, [x0, #48]
    ldr w10, [x0, #56]
    cmp x9, x3
    csel w11, w16, w17, eq
    cmp x8, x3
    csel w11, w15, w11, eq
    cmp x7, x3
    csel w11, w14, w11, eq
    cmp x6, x3
    csel w11, w13, w11, eq
    cmp x5, x3
    csel w11, w12, w11, eq
    cmp x4, x3
    csel w11, wzr, w11, eq
    cmp w11, w10
    csel w11, w11, w17, lo
    str w11, [x2], #4
    add x0, x0, #64
    subs x1, x1, #1
    b.ne Lrow
Lend:
    ret
