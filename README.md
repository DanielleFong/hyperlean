# HyperLean

A shared proof checker for Lean 4. Verify an environment once, then send independent theorem fragments or build immutable branches over a local Unix socket. The verified checker is based on [ConLeche](https://github.com/leanprover/con-leche/tree/442df7edad19516790536bd8b7d495c2ad08b884). HyperLean adds session and branch operations with Lean proofs.

[Project & benchmark lab](https://hyperlean.dev) · [Source](https://github.com/DanielleFong/hyperlean) · [Releases](https://github.com/DanielleFong/hyperlean/releases)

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
