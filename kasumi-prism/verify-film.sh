#!/bin/bash
# Decode the entire film including audio. Check frame continuity and repeats.
set -euo pipefail
cd "$(dirname "$0")"
dir=${1:-../output}
film="$dir/Kasumi-Prism.mp4"
stream_value() {
    ffprobe -v error -select_streams "$1" -show_entries "stream=$2" -of csv=p=0 "$film"
}
test "$(stream_value v:0 codec_name)" = hevc
test "$(stream_value v:0 profile)" = 'Main 10'
test "$(stream_value v:0 pix_fmt)" = yuv420p10le
test "$(stream_value v:0 color_space)" = bt709
test "$(stream_value v:0 codec_tag_string)" = hvc1
test "$(stream_value v:0 width)" = 3840
test "$(stream_value v:0 height)" = 2160
test "$(stream_value v:0 r_frame_rate)" = "60/1"
test "$(stream_value v:0 duration)" = "20.000000"
test "$(stream_value a:0 duration)" = "20.000000"
test "$(stream_value a:0 channels)" = 2
test "$(stream_value a:0 sample_rate)" = 48000
ffmpeg -xerror -nostdin -v error -i "$film" \
    -map 0:v:0 -vf scale=480:270 -fps_mode passthrough -f framemd5 pipe:1 \
    -map 0:a:0 -f null - | awk -F, '
    !/^#/ {
        if($3!=n+0) gap=1
        if(!($NF in seen)) count++
        seen[$NF]=1
        n++
    }
    END {
        printf "%d frames, %d distinct thumbnails, %d timestamp gaps\n", n, count, gap+0
        if(gap || n!=1200 || count!=1200) exit 1
    }'
ffmpeg -nostdin -i "$film" -vn -af ebur128=peak=true:framelog=verbose -f null - 2>&1 |
  awk '/Summary:/{x=1} x && (/I: /||/LRA: /||/Peak: /){print}
       x && /I: /{integrated=$2+0} x && /Peak: /{p=$2+0; ok=1}
       END {if(!ok || !(p < 0 && integrated > -40 && integrated < 0)) exit 1}'
echo "PASS: 3840 x 2160, 60 fps, 20 s, stereo 48 kHz"

for name in Chamber Ignition Vortex Return; do
    film="$dir/Kasumi-Prism-$name-8K.png"
    test "$(stream_value v:0 width)" = 7680
    test "$(stream_value v:0 height)" = 4320
    test "$(stream_value v:0 pix_fmt)" = rgb48be
    ffmpeg -nostdin -v error -xerror -i "$film" -f null -
    echo "PASS: $name 7680 x 4320 RGB 16 bits/channel"
done
