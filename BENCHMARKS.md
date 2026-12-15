# Reading the HyperLean benchmarks

[Explore the trials](https://hyperlean.dev/compare/) · [Browse the 32 method notes](https://hyperlean.dev/methods/) · [Replay instructions](README.md#reproduce-the-benchmark)

## The denominator matters

All headline timings cover a new process, parsing, verification and teardown of each full solution export. The same SHA-256 and byte count apply across the compared NDJSON engines. The [raw file](site/data/matched.json) has two samples per checker and development. Each series ran in opposite orders on a shared Apple M4 Max. The harness timed one program at a time and requested 14 workers. System file caches were warm. Hashing, compilation and file acquisition were outside the stopwatch. These measurements do not cover elaboration, search, completion of missing proofs, or checking the correspondence between a solution and a challenge statement.

The stock denominator is an earlier one-thread Lean 4.36 ordered replay. The project launcher started from an empty environment, applied the axiom policy, called the official kernel on each declaration group and audited generated constants. The [stock receipts](site/data/resident-openai.json) are also embedded in [the Anthropic](site/data/resident-anthropic.json) and [ABC](site/data/resident-alpoge.json) worker records. They were not interleaved with the later comparison. Earlier HyperLean runs took as long as 36.53 s for ABC under load. Avoid interpreting the reported ratios as guaranteed latency.

The three exports total 8,246,412,047 bytes and 465,358 declaration occurrences. Independent readers group the input into 452,206 records, counting inductives together with generated members. The counters are checked within each reader's representation.

## Competitors

Pinned [Arena entries](https://github.com/leanprover/lean-kernel-arena/tree/70b7ebefec28caa8aa742a028c67b3c5a0c69a74/checkers) supplied the comparison set. slean used revision 94f6700, a native CPU dist build and an alternate profile-guided build trained on local Init and Std exports. The latter also raised the session limit. Nano-Lean used v0.4.8, with Rust PGO and the acceptance cache disabled. The ordinary schedule was fastest on some inputs. Our separately measured [cost-aware variant](site/data/nano.json) reduced peak memory on all three, with mixed timing results. The offline explorer includes additional one-thread Leaner, Alien and Lean.jl runs under different system load. The Arena reports instruction-derived virtual CPU time. This site uses wall time.

The independent verifier uses the [ConLeche parallel parser and job pool](https://github.com/leanprover/con-leche/tree/442df7edad19516790536bd8b7d495c2ad08b884/ConLeche/Driver). Its strongest peers in the main comparison remained about 4.8–7.0 times faster. Every HyperLean process in that set had a lower peak RSS than the compared peers on its input.

## New experiments on the same exports

The [fragment study](experiments/fragment/) separates a structural census, fresh verification, repeated branches and device-only lookup timings. The later 30-run series was collected on a busy machine with overlapping jobs. The earlier comparison above remains the source of the homepage numbers. Hashes and per-trial timings are available for each series.

## Four distinct questions

1. **Fresh process.** How long does a complete check take with no prior verified base? The homepage uses this measurement.
2. **Resident session.** Can agents share what has already been checked? We sent the same request from 32 clients concurrently, then 1,024 distinct synthetic Nat equality proofs. Exactly two had deliberately wrong results. The broker still checked every distinct candidate. Its startup and throughput figures describe the original local broker and machine.
3. **Experimental native path.** A provisional C++ driver started from a separately attested memory image and traced work hints. It achieved 6.51× on OpenAI, 9.42× on Anthropic and 7.17× on ABC, excluding preparation. This is a shadow experiment and does not authorize proofs.
4. **Module carriers.** The .olean comparison used the same declarations re-encoded by Lean. The original single-module and split trials failed or were interrupted. Separate diagnostic chains used stock-regenerated recursor types and rule bodies with changed binder metadata, preserving original theorem values. Module timings exclude conversion costs. There is no full successful FrankenLean result for the Anthropic chain. Do not combine these numbers with NDJSON runs.

## Proof boundaries

The [session theorem](HyperLean/Sound.lean), [branch history theorem](HyperLean/Provenance.lean) and [binder-only transfer](HyperLean/Binder.lean) concern the implemented Lean functions. Authorization requires a verified parent. Similarity or hash agreement alone does not establish that two projects share an environment. [Strict closure results](site/data/overlap.json) and [binder-insensitive candidates](site/data/ordinary.json) measure different things.

The [36-root export](https://github.com/DanielleFong/hyperlean/releases/download/v0.1.0/hyperlean-proofs.ndjson.gz) covers force-loop and session proofs. Later provenance and binder lemmas are checked in the source build. [The receipts](site/data/proofs.json) include axiom dependencies and a final-proof mutation. The claims use ConLeche's set-theory assumptions and do not verify the compiler, transport, native kernel or filesystem. The modified C++ kernel proof remains open.
