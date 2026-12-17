#!/bin/bash
# Deterministic 60 Hz physics. Pipe the movie directly to the encoder.
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-../output}
mkdir -p "$out"
make -j3 build/capture build/breath.wav
work="$(mktemp -d "$out/.kasumi.XXXXXX")"
trap 'rm -f "$work/Kasumi.mp4" "$work/Kasumi.png" "$work/Kasumi-preview.jpg"; rmdir "$work"' EXIT
input=(-f rawvideo -pixel_format bgra -video_size 3840x2160 -framerate 60 -i pipe:0)
opts=(--width 3840 --height 2160 --fps 60 --grid 128 --quality 3)
build/capture "${opts[@]}" --frames 1200 |
  ffmpeg -hide_banner -loglevel error -nostdin "${input[@]}" -i build/breath.wav \
    -map 0:v:0 -map 1:a:0 -vf 'scale=out_color_matrix=bt709:flags=lanczos+accurate_rnd,format=yuv420p' \
    -c:v libx264 -profile:v high -preset fast -crf 15 -g 120 -colorspace bt709 \
    -color_primaries bt709 -color_trc bt709 -c:a aac -b:a 256k -movflags +faststart \
    -metadata title="KASUMI — Breath" -t 20 "$work/Kasumi.mp4"
build/capture "${opts[@]}" --start 0.4 | ffmpeg -loglevel error -nostdin "${input[@]}" \
    -frames:v 1 -update 1 -pix_fmt rgb24 "$work/Kasumi.png"
ffmpeg -v error -nostdin -i "$work/Kasumi.png" -vf 'scale=1280:720:flags=lanczos' \
    -q:v 2 -frames:v 1 -update 1 "$work/Kasumi-preview.jpg"
for f in Kasumi.mp4 Kasumi.png Kasumi-preview.jpg; do mv "$work/$f" "$out/$f"; done
