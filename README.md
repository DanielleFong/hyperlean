# HyperLean

A shared proof checker for Lean 4. Verify an environment once, then send independent theorem fragments or build immutable branches over a local Unix socket. The verified checker is based on [ConLeche](https://github.com/leanprover/con-leche/tree/442df7edad19516790536bd8b7d495c2ad08b884). HyperLean adds session and branch operations with Lean proofs.

[Project & benchmark lab](https://hyperlean.dev) · [Source](https://github.com/DanielleFong/hyperlean) · [Releases](https://github.com/DanielleFong/hyperlean/releases)

## What changed

A fresh check of Anthropic’s four-sphere development went from 32 minutes on the one-thread stock path to 65 seconds with 14 workers on the same M4 Max. ConLeche makes declaration order explicit so workers can check different records against one shared index. HyperLean keeps the checked environment alive for the next candidate and proves how that history carries over to new branches. See the [trial conditions and matched peer results](#measurements).

The new [fragment experiments](experiments/fragment/) explore reuse during a first check and across requests. We built a [typed fragment tree](HyperLean/Tree.lean), a [checked 32-bit expression index](HyperLean/Intern.lean) and [a Lean model of the register operations](HyperLean/Probe.lean). The experiments include ARM64, Intel AVX2, Metal, CUDA and CPU XLA runs. The v0.1.0 worker stays unchanged. The core compiles from Lean through C. Rust is used in comparison and browser experiments.

## Run a release

From an extracted package on macOS or Linux with Python 3.12 or newer, run:

```sh
python3 scripts/smoke.py
bin/hyperlean-worker examples/base-zero.ndjson 4 check
python3 swarm.py examples/base-zero.ndjson --socket /tmp/hyperlean.sock --jobs 4
```

In a second shell, from the same directory:

```sh
python3 client.py /tmp/hyperlean.sock hello
python3 client.py /tmp/hyperlean.sock check examples/fresh.ndjson
python3 client.py /tmp/hyperlean.sock fork examples/fresh.ndjson
python3 client.py /tmp/hyperlean.sock check examples/fresh-wrong.ndjson
```

The last check should fail. Use the returned branch token with `--parent TOKEN` to continue a branch. Each request has fresh numeric IDs and refers to constants from its parent by name. A removed handle cannot be reused. The worker coalesces overlapping identical checks and serializes requests to the Lean process. Use a private socket directory for trusted clients. This is a local research prototype without hostile-input resource isolation.

The module reader accepts `bin/hyperlean-module SEARCH_DIRECTORY MODULE_NAME 4 check`. Use a Lean module name such as `Init.Prelude`, without the file extension. The input must include its dependencies.

## Build from source

Install the Lean version in `lean-toolchain`, Python 3.12+, curl and a C toolchain. Run `scripts/build.sh`. Executables are in `.lake/build/bin/`. Run `lake build` for the additional proof targets. The first build downloads and verifies the pinned dependency archive. See `notices/` for upstream terms.

## Scope

The semantic claims in `HyperLean/Sound.lean` depend on ConLeche's explicit set-theory interface. They concern accepted declarations and do not certify the transport, binary parser, compiler or an entire alternate C++ kernel. For exact compatibility use the stock Lean kernel. Report inconclusive results separately from mathematical refutations.

## Measurements

The [interactive explorer](https://hyperlean.dev/compare/) and [raw trial data](site/data/matched.json) cover three complete, unchanged proof exports. The four new configurations launched twice in opposite orders on an M4 Max, with 14 workers requested. Stock was an earlier one-thread run of Lean 4.36.0 ordered verification. File-system caches were warm and the host was shared. The observed process ratios include input handling, algorithms, and parallelism. They are not a per-core comparison.

| Complete export | Declarations | Earlier stock | HyperLean | Stock / HyperLean | Fastest peer in the series |
|---|---:|---:|---:|---:|---:|
| OpenAI four-sphere | 134,819 | 396.88 s | 17.50 s | 22.7× | slean, 2.51 s |
| Anthropic four-sphere | 194,969 | 1,932.31 s | 65.17 s | 29.7× | Nano-Lean, 13.68 s |
| Alpöge ABC | 135,570 | 242.92 s | 14.42 s | 16.8× | slean with local PGO, 2.29 s |

Earlier HyperLean trials on ABC took 27.87 and 36.53 seconds. Stock and alternative checkers also disagreed on the encoding of a contracted recursive index. See the [cross-checker control](site/data/recursor-check.json) and [original example](examples/Bare.lean). No false theorem was demonstrated. The general soundness of the experimental C++ modifications remains open.

The [32 technique notes](https://hyperlean.dev/methods/) distinguish experiments from shipped features. The device lab checks proposed substitutions. [Source and limitations](device/README.md). The [research archive](experiments/README.md) includes the four-action reduction policy, force model, CUDA trials and alternate scheduler. The benchmark snapshot predates the standalone packaging. The release broker uses a portable private file copy for session startup.

## Distribution and attribution

Apple Silicon and Linux x86-64 were tested on native CPUs. Intel macOS was checked under Rosetta and Linux ARM64 under QEMU user emulation. These are research binaries, without Apple notarization. No performance numbers from emulation appear in the benchmark table. The source package does not include third-party competitor binaries or private development corpora.

The verified engine comes from [ConLeche](https://github.com/leanprover/con-leche). The project uses [Lean 4](https://github.com/leanprover/lean4). Their notices are retained under notices/. The comparison set follows [Lean Kernel Arena](https://arena.lean-lang.org/). Local wall times are distinct from the Arena's instruction-based scores. No sponsorship or endorsement by the benchmarked projects is implied.

## Website

The static site lives in site/. Preview with `python3 -m http.server 8977 --directory site`. Run `python3 scripts/guide.py` to rebuild the field guide. The included ci/build.yml is a reference build matrix. It is not active on this repository.

### Reproduce the benchmark

With the source build complete, run one of these commands. Each downloads its pinned compressed solution export from [MIT](https://math.mit.edu/~drew/exotic4sphere/) unless already present. You need curl, zstd, and up to 5 GB of temporary disk space for one case. Use `--file /path/to/export.ndjson` to run on an existing decompressed file or `--worker /path/to/hyperlean-worker` to test a packaged binary.

```sh
python3 scripts/replay.py openai
python3 scripts/replay.py anthropic
python3 scripts/replay.py alpoge
```

[Source URLs](site/data/sources.json) include the anonymized rational ABC solution from project 11. The script checks the uncompressed size, SHA-256 and expected record count. It times only the fresh worker process. The [post-packaging test](site/data/release-replay.jsonl) confirmed all three inputs with the same Apple Silicon worker digest as the original matched benchmark. Its single-run times are reported separately.

See the [measurement guide](BENCHMARKS.md) for the protocols, hardware tests and limits.

### Check the site

`python3 scripts/check_site.py` verifies the committed experiment counts, checker hashes, trial order, timing ratios, local links and 32 field notes. To test browser behavior, install Playwright and Chromium in a development environment, serve the site as described above and run `node tests/site.mjs`. Set `BASE=https://hyperlean.dev` to check production. The test exercises 13 viewport widths, the benchmark controls, branch diagram, trace explorer and substitution proposals. WebGPU is tested if an adapter is available.
