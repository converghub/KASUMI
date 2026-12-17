#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
make build/record
mkdir -p build measurements
build/record 3840 2160 0 299 1 measurements/film.csv |
ffmpeg -nostdin -hide_banner -loglevel warning -y -f rawvideo -pix_fmt bgra -s 3840x2160 -framerate 60 -i - \
 -vf 'scale=out_color_matrix=bt709:out_range=tv,format=p010le' -color_range tv -colorspace bt709 -color_primaries bt709 -color_trc bt709 \
 -an -c:v hevc_videotoolbox -profile:v main10 -b:v 90M -tag:v hvc1 -g 60 -movflags +faststart build/Kasumi-Crown-4K60.mp4
build/record 3840 2160 260 260 1 measurements/hero.csv | ffmpeg -nostdin -loglevel error -y -f rawvideo -pix_fmt bgra -s 3840x2160 -i - -frames:v 1 -pix_fmt rgb24 build/Kasumi-Crown.png
ffmpeg -nostdin -loglevel error -y -i build/Kasumi-Crown.png -vf 'scale=1440:810:flags=lanczos' -q:v 1 build/Kasumi-Crown-preview.jpg
build/record 1280 720 0 299 1 measurements/axis.csv .18 3.65 0 | ffmpeg -nostdin -loglevel error -y -f rawvideo -pix_fmt bgra -s 1280x720 -framerate 60 -i - -i build/Kasumi-Crown-4K60.mp4 \
 -filter_complex '[0:v]scale=1280:720:out_color_matrix=bt709:out_range=tv,format=yuv420p[a];[1:v]scale=1280:720:flags=lanczos,format=yuv420p[b];[a][b]hstack=inputs=2:shortest=1[v]' -map '[v]' -an -c:v h264_videotoolbox -b:v 23M -g 60 -colorspace bt709 -color_primaries bt709 -color_trc bt709 -movflags +faststart build/Kasumi-Crown-AB.mp4
