#!/bin/bash
# Compare a build from before the large-grid iteration limit change with this build.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p measurements
reference=${1:-build/pre-fix/capture}
for q in 4 5; do
    for path in "$reference" build/capture; do
        name=final
        if [[ "$path" == "$reference" ]]; then name=prior; fi
        "$path" --width 3840 --height 2160 --grid 128 --tracer 160 --quality "$q" --fps 60 --deep \
            --frames 4 --start 1.05 --interval 336 2>"build/$name-$q.txt" |
            shasum -a 256 > "measurements/$name-$q.sha256"
    done
    cmp "measurements/prior-$q.sha256" "measurements/final-$q.sha256"
    echo "Q$q matches at frames 63, 399, 735, 1071"
done
