#!/bin/bash
# Run on the GPU machine. Pass the directory holding the three trace files.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
dir=${1:?expected trace directory}
arch=${CUDA_ARCH:-native}
build=$(mktemp -d)
trap 'rm -f "$build/probe" "$build/compact"; rmdir "$build"' EXIT
nvcc -std=c++17 -O3 -arch="$arch" "$src/Probe.cu" -o "$build/probe"
extra=()
if grep -qw avx2 /proc/cpuinfo 2>/dev/null; then extra=(-Xcompiler=-mavx2); fi
nvcc -std=c++17 -O3 -arch="$arch" "${extra[@]}" "$src/Compact.cu" -o "$build/compact"
for program in probe compact; do
    for case in abc anthropic-sphere four-sphere; do
        nvidia-smi --query-gpu=name,utilization.gpu,memory.used --format=csv,noheader >&2
        "$build/$program" "$dir/$case.bin"
    done > "$dir/$program.jsonl"
done
