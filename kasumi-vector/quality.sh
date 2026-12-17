#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
uv run --offline matrix.py --self-test --out "${1:-measurements/quality}" --wait "${2:-0}" \
    prism=../output/Kasumi-Prism.mp4 live=../output/Kasumi-Live.mp4 \
    vector=../output/Kasumi-Vector.mp4 control=build/Kasumi-Control.mp4 \
    norm=build/Kasumi-Norm.mp4 baseline=build/Kasumi-Baseline.mp4 \
    projection=build/Kasumi-Projection.mp4 optics=build/Kasumi-Optics.mp4 lift=build/Kasumi-Lift.mp4
