#!/bin/bash
# No drawable, video readback or encoder in timed intervals.
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-measurements/timing}
mkdir -p "$out"
make -j3 build/capture tables
base=(--width 3840 --height 2160 --grid 128 --tracer 160 --fps 60 --bench)
capture(){
    local tag="$1" mode="$2"
    shift 2
    build/capture "${base[@]}" --sparse --detail 0.5 --quality 7 --solver "$mode" \
        --timings "$out/$tag.csv" --trace "$out/$tag-pressure.csv" "$@" 2>"$out/$tag.txt"
    echo "$tag"
    tail -n 2 "$out/$tag.txt"
}
# Three full 20 s camera passes per policy, balanced for order.
for run in 1 2 3; do
    case "$run" in
      1) order="dual live norm";;
      2) order="live norm dual";;
      3) order="norm dual live";;
    esac
    for mode in $order; do
        tag="$mode$run"
        if [[ "$mode" == dual ]]; then tag="tour$run"; fi
        capture "$tag" "$mode" --tour --frames 1201
    done
done
capture film dual --frames 1200
capture zoom dual --interactive --zoom 1.65 --frames 1801
capture vector lift --frames 1200
# Standalone historical Live binary if present. Otherwise use the exact
# solver policy in the instrumented build and identify which executable ran.
if [[ -x ../kasumi-live/build/capture ]]; then
    exe=(../kasumi-live/build/capture)
else
    exe=(build/capture --solver live)
fi
shasum -a 256 "${exe[0]}" build/capture build/*.metallib >"$out/binaries.sha256"
"${exe[@]}" "${base[@]}" --quality 5 --frames 1200 --timings "$out/original.csv" 2>"$out/original.txt"
python3 timing.py "$out" | tee "$out/results.txt"
