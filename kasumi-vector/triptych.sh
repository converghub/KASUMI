#!/bin/bash
# Three unscaled 1280x2160 centre crops, simultaneous PTS, original Dual score.
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d build/triptych.XXXXXX)"
trap 'rm -f "$tmp/out.mp4"; rmdir "$tmp"' EXIT
label() {
    local colour=$1 word=$2 sub=$3
    printf '%s' "crop=1280:2160:1280:0,drawbox=x=48:y=51:w=360:h=105:c=0x060e16@0.86:t=fill,drawbox=x=48:y=51:w=5:h=105:c=$colour:t=fill,drawtext=fontfile=/System/Library/Fonts/Supplemental/Arial Bold.ttf:text=$word:x=78:y=69:fontsize=36:fontcolor=white,drawtext=fontfile=/System/Library/Fonts/Supplemental/Arial.ttf:text=$sub:x=79:y=114:fontsize=23:fontcolor=$colour"
}
stack="[0:v]$(label 0x9ec6dc LIVE 'Original renderer')[a];[1:v]$(label 0xffc082 DUAL 'Two pressure goals')[b];[2:v]$(label 0xbdd9ee PRISM 'Offline reference')[c];[a][b][c]hstack=inputs=3:shortest=1,drawbox=x=1279:y=0:w=2:h=ih:c=0x182636:t=fill,drawbox=x=2559:y=0:w=2:h=ih:c=0x182636:t=fill,format=p010le[out]"
input=(-threads 4)
ffmpeg -nostdin -v error -xerror "${input[@]}" -i ../output/Kasumi-Live.mp4 \
   "${input[@]}" -i ../output/Kasumi-Dual.mp4 "${input[@]}" -i ../output/Kasumi-Prism.mp4 \
   -filter_complex_threads 3 -filter_complex "$stack" -map '[out]' -map 1:a:0 -t 20 -fps_mode passthrough \
   -c:v hevc_videotoolbox -profile:v main10 -tag:v hvc1 -b:v 112M -g 60 \
   -colorspace bt709 -color_primaries bt709 -color_trc bt709 -color_range tv -c:a copy \
   -metadata title="KASUMI   /   Live, Dual, Prism" -movflags +faststart "$tmp/out.mp4"
mv "$tmp/out.mp4" ../output/Kasumi-Dual-ABC.mp4
./verify-film.sh ../output/Kasumi-Dual-ABC.mp4 >measurements/abc-check.txt
cat measurements/abc-check.txt
