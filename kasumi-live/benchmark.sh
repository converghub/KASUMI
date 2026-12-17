#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
make -j3 build/capture
out=${1:-measurements}
mkdir -p "$out"
measure() {
    local name="$1"
    shift
    build/capture --width 3840 --height 2160 --grid 128 --tracer 160 --quality 5 --fps 60 --bench \
        "$@" --timings "$out/$name.csv" 2>"$out/$name.txt"
    tail -n 2 "$out/$name.txt"
}
measure tour1 --tour --frames 1201
measure tour2 --tour --frames 1201
measure tour3 --tour --frames 1201
measure film --frames 1200
measure zoom --interactive --zoom 1.65 --frames 1801
python3 timing.py "$out" | tee "$out/results.txt"
