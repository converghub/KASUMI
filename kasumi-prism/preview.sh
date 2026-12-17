#!/bin/bash
# Optional playback version for devices without HEVC Main 10 decoding.
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-../output}
temp="$(mktemp -d build/portable.XXXXXX)"
ffmpeg -v error -nostdin -xerror -i "$out/Kasumi-Prism.mp4" -map 0:v:0 -map 0:a:0 \
  -vf 'scale=1920:1080:flags=lanczos+accurate_rnd:in_color_matrix=bt709:out_color_matrix=bt709,format=yuv420p' \
  -c:v libx264 -profile:v high -crf 15 -preset fast -g 60 -colorspace bt709 -color_trc bt709 \
  -color_primaries bt709 -c:a copy -movflags +faststart "$temp/preview.mp4"
test "$(ffprobe -v error -select_streams v:0 -show_entries stream=nb_frames -of csv=p=0 "$temp/preview.mp4")" = 1200
ffmpeg -v error -nostdin -xerror -i "$temp/preview.mp4" -map 0:v:0 -map 0:a:0 -f null -
mv "$temp/preview.mp4" "$out/Kasumi-Prism-1080p.mp4"
rmdir "$temp"
