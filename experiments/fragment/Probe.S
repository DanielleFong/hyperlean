// Apple AArch64, Lean 4.36.0. A borrowed cursor scans a bounded page.
// x0 = tagged Nat search key, x1 = borrowed Page, x2 = callback.
// Tail-call the ordinary Lean-generated lookup at the first possible
// match. It still validates the term and cursor before reuse.
.text
.p2align 4
.globl _hl_seek
_hl_seek:
    tbz   x0, #0, Lslow
Lnext:
    tbnz  x1, #0, Lslow
    ldrb  w8, [x1, #7]
    cmp   w8, #1
    b.ne  Lslow
    ldr   x9, [x1, #8]
    tbz   x9, #0, Lslow
    cmp   x9, x0
    b.eq  Lslow
    ldr   x1, [x1, #40]
    b     Lnext
Lslow:
    br    x2
