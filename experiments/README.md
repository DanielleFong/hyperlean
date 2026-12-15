# Experiment archive

These are research components. The two shipped workers use ConLeche's verified mode and the session implementation in HyperLean/. They do not link a modified C++ kernel or use a GPU.

* [**fragment/**](fragment/) includes the first-pass term census, branch tree, proof-carrying substitution table, ARM64, AVX2, CUDA, Metal and XLA implementations, controls and fresh process measurements.
* **learning/** contains trace features, candidate fitting, validation and hold-out scoring. Eight counters are sampled after 64 calls. See the [live trace experiment](https://hyperlean.dev/traces/) for a self-contained replay of the frozen policies. The original raw training traces and instrumented compiler builds are external research inputs. To explore your own traces set HYPERLEAN_TRACES, HYPERLEAN_EXPORTS and HYPERLEAN_SLICES. The fitting scripts require NumPy. They expect the original 25-column schema and check input hashes.
* **reducer/** contains experimental C++ fragments for Lean 4.36.0. The environment has to validate any proposed equations. Native simulation and the proof of the entire C++ checker remain open. This is not a standalone replacement library.
* **scheduler/** contains the window scheduler used in a fork of [Nano-Lean v0.4.8](https://github.com/sdiehl/nano-lean/tree/cd5f470d6be6cd921842e9d119eaa60cf89604ae). Costs determine scheduling only. The prior trace cost is not included in repeated-run timings. See [experiment data](../site/data/nano.json).
* **swarm.rs** uses the [slean worker](https://github.com/vjeux/slean/tree/94f6700d7f516ffec233636d17fedc2a9322ad9b) in a separate competing-proof experiment. It depends on that checkout and the original trial tape. The measured 21.31× includes candidate generation, compared with a grouped Lean baseline on 1,024 related witnesses. The two deliberately invalid witnesses were refused. This is a different baseline from the whole-export comparison.
* **cuda/** contains GPU experiments in scope analysis and scoring. These do not establish proof acceptance. The [browser implementation](../device/) produces local substitution proposals.

The private scripts that acquire secret credentials, external project checkouts, original multi-gigabyte inputs and toolchain binaries are outside this repository.
