#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
make build/record
dest="${1:-build/timing}"
mkdir -p "$dest"
for i in 1 2 3; do
    CROWN_INIT="$dest/start-$i.csv" build/record 3840 2160 0 299 0 "$dest/run4k-$i.csv"
done
