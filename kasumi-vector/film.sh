#!/bin/bash
# Record the film camera offline. No frame is loaded from a previous movie.
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-../output}
# Keep the original Live and Prism masters immutable.
motion=(--sparse --detail 0.5)
policy=lift
q=7
case ${2:-vector} in
    vector) name=Kasumi-Vector ;;
    dual) policy=dual; name=Kasumi-Dual; make tables ;;
    dualcontrol) policy=dual; q=4; name=Kasumi-DualControl; make tables ;;
    control) q=4; name=Kasumi-Control ;;
    norm) policy=norm; name=Kasumi-Norm ;;
    optics) q=5; name=Kasumi-Optics ;;
    lift) q=5; motion=(--detail 0); name=Kasumi-Lift ;;
    projection) policy=vector; name=Kasumi-Projection ;;
    baseline) policy=live; name=Kasumi-Baseline ;;
    *) echo "Usage $0 output-folder [vector|dual|dualcontrol|control|norm|optics|lift|projection|baseline]" >&2; exit 2;;
esac
mkdir -p "$out" build measurements
make -j3 build/capture build/breath.wav
work="$(mktemp -d build/vector-film.XXXXXX)"
input=(-nostdin -v error -f rawvideo -pix_fmt rgba64le)
build/capture --solver "$policy" "${motion[@]}" --trace "measurements/$name-pressure.csv" --dump "build/$name.bin" \
    --grid 128 --tracer 160 --quality "$q" --width 3840 --height 2160 --deep \
    --fps 60 --frames 1200 --timings "measurements/$name-encode.csv" 2>"measurements/$name-encode.txt" |
  ffmpeg "${input[@]}" -s 3840x2160 -framerate 60 -i pipe:0 -i build/breath.wav \
    -map 0:v:0 -map 1:a:0 -vf 'scale=out_color_matrix=bt709:flags=accurate_rnd+lanczos,format=p010le' \
    -c:v hevc_videotoolbox -profile:v main10 -tag:v hvc1 -b:v 112M -g 60 \
    -colorspace bt709 -color_primaries bt709 -color_trc bt709 -c:a aac -b:a 320k \
    -metadata title="$name" -movflags +faststart -t 20 "$work/$name.mp4"
mv "$work/$name.mp4" "$out/"
rmdir "$work"
echo "Recorded $out/$name.mp4"
