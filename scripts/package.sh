#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
platform="$1"
dir="dist/hyperlean-$platform"
mkdir -p "$dir/bin" "$dir/scripts"
cp .lake/build/bin/hyperlean-worker .lake/build/bin/hyperlean-module "$dir/bin/"
cp -R examples notices "$dir/"
cp README.md swarm.py client.py lean-toolchain "$dir/"
cp scripts/smoke.py "$dir/scripts/"
python3 "$dir/scripts/smoke.py"
export COPYFILE_DISABLE=1
tar -C dist -czf "$dir.tar.gz" "hyperlean-$platform"
