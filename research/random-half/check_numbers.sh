#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B scratch/deep-floor/emit_tide.py
python3 -B scratch/deep-floor/emit_spread.py
python3 -B scratch/lift1024/emit.py
python3 -B scratch/lift1024/test_rates.py
python3 -B scratch/lift1024/check.py
