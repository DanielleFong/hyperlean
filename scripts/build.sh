#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 scripts/fetch.py
lake build hyperlean-worker hyperlean-module
python3 scripts/smoke.py
