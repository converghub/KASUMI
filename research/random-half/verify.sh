#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 ]]; then echo "Usage: bash verify.sh NEW_OUTPUT_DIRECTORY" >&2; exit 2; fi
root=$(cd "$(dirname "$0")" && pwd -P)
project=$root
if [[ ! -d "$root/.lake/packages/mathlib" && -f "$root/../lean-gate/lakefile.toml" ]]; then project="$root/../lean-gate"; fi
case "$1" in /*) out=$1;; *) out=$PWD/$1;; esac
cd "${MATHLIB_PROJECT:-$project}"
if [[ -d "$PWD/.local/lean-4.19.0-darwin_aarch64/bin" ]]; then
  export PATH="$PWD/.local/lean-4.19.0-darwin_aarch64/bin:$PATH"
fi
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=2
lake env python3 -B "$root/verify.py" "$out"
