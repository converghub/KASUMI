#!/bin/bash
# BT.709 limited range -> RGB via the same filter for all five films.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build/ab
export_four() {
  ffmpeg -nostdin -loglevel error -threads 4 -i "$1" -an \
    -vf "select='eq(n,24)+eq(n,399)+eq(n,735)+eq(n,1092)',scale=in_color_matrix=bt709:in_range=limited:out_range=full:flags=accurate_rnd+lanczos,format=bgra" \
    -fps_mode passthrough -c:v libwebp -lossless 1 -compression_level 2 -start_number 0 -y "build/ab/$2%d.webp"
}
for name in "${@:-all}"; do
  case $name in
    prism) export_four ../output/Kasumi-Prism.mp4 prism ;;
    control) export_four build/Kasumi-Control.mp4 control ;;
    live) export_four ../output/Kasumi-Live.mp4 live ;;
    dual) export_four ../output/Kasumi-Dual.mp4 dual ;;
    dualcontrol) export_four build/Kasumi-DualControl.mp4 dualcontrol ;;
    vector) export_four ../output/Kasumi-Vector.mp4 vector ;;
    norm) export_four build/Kasumi-Norm.mp4 norm ;;
    all) "$0" prism live control norm vector ;;
    *) exit 2 ;;
  esac
done
