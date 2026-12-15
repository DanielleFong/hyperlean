#!/bin/bash
set -eu
cd "$(dirname "$0")/../.."
src=experiments/fragment
out=.build/next
mkdir -p "$out"
clang -c "$src/Batch.S" -o "$out/batch.o"
swiftc -O -import-objc-header "$src/Batch.h" "$src/Metal.swift" "$out/batch.o" -framework Metal -o "$out/batch"
"$out/batch" "$src/Probe.metal" "$out"/trace/{abc,anthropic-sphere,four-sphere}.bin >"$out/device.json"
