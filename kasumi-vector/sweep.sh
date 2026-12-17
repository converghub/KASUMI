#!/bin/bash
# Use even whole seconds only for selecting transport. Hold odd seconds out.
set -euo pipefail
cd "$(dirname "$0")"
make -j3 build/capture
mkdir -p build/sweep measurements/sweep
ffmpeg -loglevel error -threads 4 -i ../output/Kasumi-Prism.mp4 -an \
 -vf "select='not(mod(n,120))',scale=960:540:in_color_matrix=bt709:in_range=limited:out_range=full:flags=area,format=bgra" \
 -fps_mode passthrough -f rawvideo -y build/sweep/ref.raw
while read -r policy blend h q; do
    name="$policy-$blend-$h-$q"
    echo "$name"
    build/capture --grid 128 --tracer "$h" --solver "$policy" --detail "$blend" \
      --trace "measurements/sweep/$name.csv" --width 960 --height 540 --fps 60 --quality "$q" \
      --frames 10 --interval 120 2>"measurements/sweep/$name.txt" >"build/sweep/$name.raw"
done <<'LIST'
live 0 160 5
norm 0 160 5
vector 0 160 5
lift 0 160 5
lift 0 160 6
lift 0.25 160 6
lift 0.5 160 6
lift 0.75 160 6
lift 1 160 6
lift 0 176 6
lift 0.5 176 6
lift 0 192 6
LIST
for blend in 0.25 0.5 0.75; do
    name="sparse-$blend-160-5"
    echo "$name"
    build/capture --grid 128 --tracer 160 --solver lift --detail "$blend" --sparse \
      --trace "measurements/sweep/$name.csv" --width 960 --height 540 --fps 60 --quality 5 \
      --frames 10 --interval 120 2>"measurements/sweep/$name.txt" >"build/sweep/$name.raw"
done
uv run --offline sweep.py
