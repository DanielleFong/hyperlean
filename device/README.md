# Substitution lab

[Run the browser lab](https://hyperlean.dev/lab/) or download the self-contained HTML from the release. The experiment sends no proof data to a server. Sparse substitution proposals are checked independently in JavaScript. The native validator reconstructs expressions with Lean 4.36 against the original slices. See [the archived results](../site/data/device.json).

The lab exercises substitution, not whole-file verification. To regenerate it from the matching four original slices, use Node.js and a Rust toolchain with wasm32-unknown-unknown installed. From this directory run:

```sh
node build.mjs /path/to/slices
```

The input file names are the keys in inputs.json with the extension .ndjson. The input SHA-256 checks must pass. The HTML and WASM module appear in .build/. The pinned inputs are derived benchmark subsets. The release HTML embeds their projected graphs so the original private research directory is unnecessary for replay.
