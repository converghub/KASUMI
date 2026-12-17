#!/bin/bash
# Air-gapped export after the soundtrack is synthesized. Only the four stills
# occupy raw disk space. Every 4K frame goes straight from Metal to the encoder.
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-../output}
mkdir -p "$out" build measurements
make -j3 build/capture build/breath.wav
work="$(mktemp -d build/prism-film.XXXXXX)"
echo "Render directory: $work"
input=(-nostdin -v error -f rawvideo -pix_fmt rgba64le)
build/capture --grid 384 --quality 4 --width 3840 --height 2160 --deep \
    --fps 60 --frames 1200 --plates "$work" 2>"$work/capture.log" |
  ffmpeg "${input[@]}" -s 3840x2160 -framerate 60 -i pipe:0 -i build/breath.wav \
    -map 0:v:0 -map 1:a:0 -vf 'scale=out_color_matrix=bt709:flags=accurate_rnd+lanczos,format=p010le' \
    -c:v hevc_videotoolbox -profile:v main10 -tag:v hvc1 -b:v 112M -g 60 \
    -colorspace bt709 -color_primaries bt709 -color_trc bt709 -c:a aac -b:a 320k \
    -metadata title="KASUMI — Prism" -movflags +faststart -t 20 "$work/Kasumi-Prism.mp4"
cp "$work/capture.log" measurements/export.txt
for i in 24 399 735 1092; do
    case $i in
        24) name=Chamber ;;
        399) name=Ignition ;;
        735) name=Vortex ;;
        1092) name=Return ;;
    esac
    base="Kasumi-Prism-$name-8K"
    ffmpeg "${input[@]}" -s 7680x4320 -i "$work/$i.rgba64le" \
        -frames:v 1 -pix_fmt rgb48be -compression_level 5 -update 1 "$work/$base.png"
    mv "$work/$base.png" "$out/$base.png"
    rm "$work/$i.rgba64le"
done
ffmpeg -nostdin -v error -i "$out/Kasumi-Prism-Chamber-8K.png" -vf 'scale=1440:810:flags=lanczos' \
    -q:v 2 -frames:v 1 -update 1 "$work/Kasumi-Prism-preview.jpg"
mv "$work/Kasumi-Prism.mp4" "$work/Kasumi-Prism-preview.jpg" "$out/"
echo "Ready: $out/Kasumi-Prism.mp4"
