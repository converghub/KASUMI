#!/bin/bash
set -euo pipefail
mkdir -p build/Crown.iconset
build/record 1024 1024 240 240 1 build/icon.csv |
ffmpeg -nostdin -loglevel error -y -f rawvideo -pix_fmt bgra -s 1024x1024 -i - -frames:v 1 build/icon.png
for n in 16 32 128 256 512; do
    sips -z $n $n build/icon.png --out build/Crown.iconset/icon_$n\x$n.png >/dev/null
    sips -z $((2*n)) $((2*n)) build/icon.png --out build/Crown.iconset/icon_$n\x$n@2x.png >/dev/null
done
iconutil -c icns -o build/Crown.icns build/Crown.iconset
