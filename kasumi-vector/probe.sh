#!/bin/bash
# Save the time sequence of right-hand sides for FP64 and fixed-RHS tests.
set -euo pipefail
cd "$(dirname "$0")"
make build/capture
mkdir -p measurements
for mode in live norm vector lift; do
  build/capture --bench --grid 128 --tracer 160 --quality 5 --fps 60 \
    --solver "$mode" --trace "measurements/probe-$mode.csv" --dump "build/$mode.bin" \
    --width 3840 --height 2160 --interval 1199 --frames 2 2>"measurements/probe-$mode.txt"
done
uv run --offline audit_pressure.py --lift --out measurements/pressure-audit.json
./replay.sh
uv run --offline audit_pressure.py --dual --lift --prefix measurements/replay- --raw-prefix replay- \
  --require-same-rhs --out measurements/replay-audit.json
uv run --offline fine_check.py --dual --out measurements/check-replay.json
