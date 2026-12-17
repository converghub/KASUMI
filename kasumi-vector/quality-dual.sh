#!/bin/bash
# The keys vector and control are the candidate and its optical reference.
# Their filenames and hashes are recorded in the sources field of summary.json.
set -euo pipefail
cd "$(dirname "$0")"
uv run --offline matrix.py --out "${1:-measurements/quality-dual}" --wait "${2:-0}" \
    prism=../output/Kasumi-Prism.mp4 vector=../output/Kasumi-Dual.mp4 \
    control=build/Kasumi-DualControl.mp4
