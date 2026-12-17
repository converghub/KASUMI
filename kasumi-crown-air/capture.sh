#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
make build/record
mkdir -p build build/capture
build/record 3840 2160 0 299 1 build/capture/film.csv |
ffmpeg -nostdin -hide_banner -loglevel warning -y -f rawvideo -pix_fmt bgra -s 3840x2160 -framerate 60 -i - \
 -vf 'scale=out_color_matrix=bt709:out_range=tv,format=p010le' -color_range tv -colorspace bt709 -color_primaries bt709 -color_trc bt709 \
 -an -c:v hevc_videotoolbox -profile:v main10 -b:v 90M -tag:v hvc1 -g 60 -movflags +faststart build/Kasumi-Crown-Air-4K60.mp4
