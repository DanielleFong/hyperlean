# Where can Lean reuse a result?

On a first check, a theorem can repeat work done inside earlier theorems. In a swarm, different agents can send the same prefix and disagree only at the last step. The two problems have different identities and different baselines.

The [native worker](../../Main.lean) is Lean 4.36 compiled through C to native code. It uses ConLeche’s verified checker. Python brokers the socket. Rust appears in the browser WASM experiment, the comparison engines and research forks. None of the experiments in this directory changes the v0.1.0 binaries.

## One pass through a file

[slean’s evaluator](https://github.com/vjeux/slean/tree/94f6700d7f516ffec233636d17fedc2a9322ad9b/crates/slean-kernel/src/nbe) represents binders as closures and shares values, substitutions and environments through small integer IDs. It remembers types and weak head forms across declarations. Its design credits [Nano-Lean](https://github.com/sdiehl/nano-lean) and [Gruszka](https://github.com/jasisz/gruszka). That suggests two separable experiments. Can we identify repeated structure cheaply? Can we safely skip an evaluation when it recurs?

[Intern.lean](../../HyperLean/Intern.lean) assigns checked UInt32 IDs. It verifies the exact expression at the proposed array slot, can fall back on a bad directory entry, and stops before wrapping the ID space. The proof shows that old references survive extension and that equal IDs on this history denote equal expressions. An ID from a different pool carries no such claim.

[InternBench.lean](../../InternBench.lean) walks the statements and bodies of theorem records, in order, from all three full exports. On a hit it stops descending into that subtree. A cross-theorem hit points below the pool size at the start of the current theorem. These are visits, so a common constant may contribute many hits. The walk includes leaves. The counters measure syntactic reuse and make no prediction about time saved.

| Export | Theorems | Unique terms | All hit visits | From earlier theorems |
|---|---:|---:|---:|---:|
| OpenAI | 104,525 | 28,093,790 | 27,763,378 | 21,078,930 |
| Alpöge ABC | 107,609 | 34,214,635 | 33,939,383 | 24,502,608 |
| Anthropic | 158,393 | 80,157,032 | 79,891,930 | 55,278,677 |
| Sum of three independent pools | 370,527 | 142,465,457 | 141,594,691 | 100,860,215 |

Across the three independent scans, 100,860,215 of 284,060,148 visits (35.5%) hit an expression already seen in a previous theorem. The input parser also shares nodes. Identical syntax alone does not show that the checker repeated the underlying computation.

[Full census](results/full-intern.jsonl) · [Five smaller inputs](results/intern.jsonl). Timing covers the separate census after parsing. This is a diagnostic pass, excluded from every checker measurement. Creating a second index is expensive. The next experiment should assign IDs during construction and key a worker-local closure by **term, local environment and universe substitution**, with the visibility boundary and checking mode fixed. Extending a context can change a lookup. Every cached answer needs a proof that it still applies.

## Shared paths

[Tree.lean](../../HyperLean/Tree.lean) is a persistent radix tree. Each edge stores the bytes, the checked child and evidence of a successful transition from this very parent. Six routing bits select a bucket. Full byte equality resolves collisions. Failed suffixes discard the tentative path. Even a constant routing function gives the same query result as replaying the ordered path. [TreeSound.lean](../../HyperLean/TreeSound.lean) composes this fact with the existing model theorem. The last proposal is always checked. This experimental structure has no eviction policy.

[TreeBench.lean](../../TreeBench.lean) submits 32 synthetic paths from a prechecked base. The small Nat equality proofs have distinct names. Each batch has 30 valid leaves and two bad bodies. Each trial starts empty, including the first construction of the parent. The handle arm knows the common prefix by construction. The tree has to discover it from separately allocated bytes. Base loading, request creation and transport are excluded. Times are medians across [six permutations](results/branches.jsonl) on the shared M4 Max, in milliseconds.

| Fragments per path | Replay each path | Discover with tree | Keep one handle | Checks avoided by tree |
|---:|---:|---:|---:|---:|
| 0 | 0.233 | 0.232 | 0.231 | 0 |
| 1 | 0.475 | 0.248 | 0.246 | 31 |
| 8 | 3.404 | 0.721 | 0.932 | 248 |
| 32 | 9.573 | 0.936 | 0.470 | 992 |
| 128 | 96.615 | 3.450 | 2.055 | 3,968 |

The 128-fragment case ran 28.0× faster than replaying each path and took 1.68× as long as carrying a handle. A preliminary two-arm run gave 17.6× over replay. The savings depend on repeated input. Use the existing worker’s handle when the caller knows the branch. The tree is for independent submissions that arrive as raw fragments.

## Substitution inside a fresh check

A sample of an OpenAI check showed reference counting, allocation, substitution, structural comparisons and hash table inserts on hot stacks. [ConLeche](https://github.com/leanprover/con-leche/blob/442df7edad19516790536bd8b7d495c2ad08b884/ConLeche/Cached/ExprOpsC.lean) already avoids traversing many unchanged terms. Its substitution memo checks the original node and full binder depth before using a stored result. The operation and arguments are fixed by the type of the memo.

We replaced that memo with a [bounded page](Page.lean.in). We tried the low bits first. They mostly tracked the binder cursor. We switched to high bits of a mixed address and cursor, varied the number of buckets and short-list cutoff, and promoted long chains to a hash table. We also tried [ARM64](Probe.S) instructions that skip unequal unboxed keys before returning to the generated lookup.

* [Eight-worker screen](results/high.json) ran four rounds each. The 64-bucket, six-entry option took ABC from 142 to 127 ms on a slice. It lost on both stress inputs.
* [One-worker screen](results/short.json) delayed allocating a directory entirely. This single-bucket variant lost on four of five inputs. The two screens use different load and worker counts.
* [Whole-file screen](results/flat.json) ran 14 workers, two rounds, reversing program order. Inputs, binary hashes, output counts, process time, maximum RSS, and load are recorded. Competitors were the same native slean and Nano-Lean binaries used for the [launch series](../../site/data/matched.json). Nano-Lean ran with its acceptance cache disabled. The alternate slean PGO build appears in the launch series only.

| Project | v0.1.0 | Page | Page + ARM64 | slean | Nano-Lean |
|---|---:|---:|---:|---:|---:|
| OpenAI | 38.50 | 50.41 | 49.08 | 4.86 | 5.49 |
| Alpöge ABC | 34.11 | 43.17 | 53.16 | 6.42 | 7.35 |
| Anthropic | 107.62 | 110.53 | 96.06 | 20.17 | 23.89 |

These are seconds, medians of two fresh process launches. The machine was very busy, including overlapping build, profiling and census work. Treat small differences as inconclusive. The first two developments both regressed with the new page and with its ARM64 pre-scan. The ARM64 variant finished both Anthropic passes sooner than the original worker, by about 11% in the median. Neither variant ships. The [launch numbers](../../BENCHMARKS.md) remain a separate series with an earlier single-thread stock denominator.

## CPU, Metal, CUDA and XLA

[The instrumented variant](capture.h) recorded at most 262,144 nonempty, nonpromoted pages with unboxed keys per slice. A per-process bijection relabeled the address-derived words. A row contains the query, up to six keys, the active length and the first equal index (6 on a miss). The search kernels ignore the answer. The captures contain 722,754 rows and 306,292 candidate matches. A candidate still requires the exact node and binder checks. This replay never authorizes a declaration.

Medians below are microseconds per entire packed batch, 21 runs after two warmups. Input buffers are already allocated and populated. The M4 Max runs Swift and handwritten [ARM64](Batch.S) on the CPU and a [Metal compute kernel](Probe.metal). GPU time uses device timestamps. Metal wall time includes submission and completion on shared buffers. The eight-way CPU times include dispatch. CPU and GPU order was fixed in this test.

| Input slice | Rows | Swift | ARM64 | ARM64 × 8 | Metal GPU | Metal wall |
|---|---:|---:|---:|---:|---:|---:|
| ABC | 262,144 | 1,284 | 283 | 165 | 37 | 279 |
| Anthropic | 198,466 | 904 | 207 | 114 | 31 | 217 |
| OpenAI | 262,144 | 1,419 | 278 | 162 | 40 | 413 |

[Apple measurements](results/metal.json). Comparing the scalar loop and branchless assembly changes both code generation and algorithm. The assembly pre-scan on actual linked pages and the packed batch kernel perform different jobs.

The Intel i9-14900KS and NVIDIA RTX PRO 6000 Blackwell Workstation Edition ran the same bytes on WSL2, CUDA 13.3.73, driver 621.47. [Probe.cu](Probe.cu) compares ordinary rows with a transposed layout. [Compact.cu](Compact.cu) assigns 32-bit IDs to the captured keys, verifies every active equality and returns one byte per query using inline PTX. Its host counterpart uses AVX2. This interner concerns lookup keys. The independent Lean census concerns actual terms.

| OpenAI slice | CPU | CUDA through sync | CUDA through readback | Upload | Build dictionary |
|---|---:|---:|---:|---:|---:|
| Original, run 1 | 1,193 | 30 | 164 | 1,787 | — |
| Original, run 2 | 1,258 | 31 | 170 | 1,607 | — |
| Compact, run 1 | 909 | 61 | 164 | 884 | 9,295 |
| Compact, run 2 | 883 | 64 | 170 | 912 | 10,621 |

[CUDA 1](results/cuda1.json) · [CUDA 2](results/cuda2.json) · [Compact 1](results/compact1.json) · [Compact 2](results/compact2.json). Resident time includes launch and synchronization. Readback totals include resident time. Setup, packing, upload, and result comparison are separate. A single upload cost more than the original CPU scan. Dispatching every lookup would be worse. A useful device experiment needs many independent operations on the same resident data.

The [XLA implementation](xla.py) uses pairs of 32-bit words so an accelerator need not implement 64-bit integer arithmetic. The [executed XLA backend was CPU](results/xla.json). The same code requests TPU explicitly and fails if unavailable. The CUDA program can target compatible GeForce devices. Neither GeForce nor TPU hardware was measured here.

## What Lean proved

* [Correct.lean](Correct.lean) checks the proposed substitution value, the pre-scan, and the 63-bit immediate encoding. We rebuilt the modified dependency and downstream proofs in a separate package. [Recorded axiom dependencies](results/proofs.json) include the substitution specifications and branch theorem.
* [Probe.lean](../../HyperLean/Probe.lean) proves that reverse conditional selects followed by a range test return the first active matching slot. Duplicate matches and arbitrary padding are allowed. Compact keys require agreement of the comparison flags. The slot proof does not model ABI, pointer lifetime, loads, compiler, assembly encoding, or driver behavior.
* [Controls](results/controls.json) cover nine cases and seven worker builds, including bad proof bodies and malformed input. [TreeTest](TreeTest.lean) forces collisions and checks branch isolation, rollback, duplicate declarations and fresh proposals. [384 synthetic vectors](results/vectors.json) cover all six nonempty lengths and every match mask. Each hardware harness also detected 128 deliberately altered output slots per batch.

The Lean code gives a semantic argument under ConLeche’s assumptions. The quick link swaps a single compiled object for screening. Only the separately rebuilt Lean package rechecks downstream proofs. The native experiments and the broader modified C++ kernel still need an end-to-end proof. Exact equivalence to stock Lean remains open, including the known [recursor policy difference](../../site/data/recursor-check.json).

## Reproduce

Run from the repository root after the [source build](../../README.md#build-from-source). Use the pinned Lean toolchain. Python 3.12 and uv suffice for the scripts. The screen uses macOS /usr/bin/time -l. Native assembly and Metal require Apple Silicon. The program writes to .build/next and keeps upstream sources untouched.

~~~sh
lake build
lake build hyperlean-tree-bench hyperlean-intern-bench
lake env lean --run experiments/fragment/TreeTest.lean
LEAN_NUM_THREADS=2 .lake/build/bin/hyperlean-tree-bench
python3 -B experiments/fragment/audit.py

# Each replay fetches and verifies its input if missing.
for label in openai alpoge anthropic; do
  python3 scripts/replay.py "$label"
done
uv run --script experiments/fragment/slices.py
for label in openai alpoge anthropic; do
  LEAN_NUM_THREADS=2 .lake/build/bin/hyperlean-intern-bench ".build/inputs/$label.ndjson"
done

f=experiments/fragment
python3 -B "$f/build.py" 64 6
python3 -B "$f/build.py" 16 4
python3 -B "$f/build.py" 8 3
python3 -B "$f/build.py" 1 3
python3 -B "$f/arm.py" p64-6
python3 -B "$f/rebuild.py"
python3 -B "$f/controls.py"
python3 -B "$f/screen.py" short 1 4 abc,four-sphere,anthropic-sphere,openai-stress,anthropic-stress release,p1-3
python3 -B "$f/screen.py" high 8 4 abc,anthropic-stress,openai-stress release,p16-4,p8-3,p64-6
python3 -B "$f/screen.py" flat 14 2 alpoge,openai,anthropic release,p64-6,asm-p64-6
~~~

To include the peer binaries, set SLEAN_BIN to the absolute path to slean-kcheck and NANO_BIN to nl-fast. Append ,slean,nano to the last argument of the flat command. HYPERLEAN_INPUTS can point to a separate directory of pinned inputs. The [reviewed upstream versions and flags](../../BENCHMARKS.md#competitors) matter.

~~~sh
python3 -B experiments/fragment/trace.py
bash experiments/fragment/run-metal.sh
python3 -B experiments/fragment/vectors.py .build/next/vectors.bin
.build/next/batch experiments/fragment/Probe.metal .build/next/vectors.bin
uv run --python 3.12 --with jax==0.12.1 python experiments/fragment/xla.py cpu .build/next/trace/*.bin
~~~

Run the following on a CUDA host with the same three packed files in the indicated directory. The script uses the installed GPU’s architecture by default. Set CUDA_ARCH=sm_120 for the tested Blackwell configuration.

~~~sh
bash experiments/fragment/run-cuda.sh .build/next/trace
~~~

On a provisioned TPU host with TPU-enabled JAX, run the following.

~~~sh
python experiments/fragment/xla.py tpu .build/next/trace/*.bin
~~~

Original exports and private traces are excluded. The extractor checks hashes, theorem roots and round-trip equality after renumbering nodes. Capture order varies with threads and allocation. Regenerate a single set of traces and compare all devices on those exact bytes. The synthetic vectors reproduce bit for bit.
