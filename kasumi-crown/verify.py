"""Verify frame metrics in the distribution. Pass another directory for a new run."""
import csv
import math
from pathlib import Path
from statistics import median
import sys

base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "measurements"
budget = 1000 / 60

def read(name, n=300):
    with (base / (name + ".csv")).open() as f:
        rows = [dict((k, float(v)) for k, v in r.items()) for r in csv.DictReader(f)]
    if len(rows) != n or any(r.get("frame", r.get("step")) != i or
                             not all(map(math.isfinite, r.values())) for i, r in enumerate(rows)):
        raise ValueError("frame count, order or nonfinite value in " + name)
    return rows

def show(label, rows):
    wall = sorted(r["wall_ms"] for r in rows)
    print(f"{label:14} n={len(rows):3} median={median(wall):.5f} "
          f"p99={wall[math.ceil(len(rows)*.99)-1]:.5f} max={max(wall):.5f} ms "
          f"over={sum(v > budget for v in wall)} GPUmax={max(r['gpu_ms'] for r in rows):.5f} ms")

print("Apple M4 Max | 3840 x 2160 | offscreen | wall budget 1000/60 ms")
if (base / "trial-4k.csv").exists():
    show("initial trial", read("trial-4k"))
runs = []
for i in range(1, 4):
    show(f"init {i}", read(f"start-{i}", 3))
    runs.append(read(f"run4k-{i}"))
    show(f"active {i}", runs[-1])
show("active pooled", sum(runs, []))
ref = runs[0]
keys = set(ref[0]) - {"fluid_ms", "gpu_ms", "wall_ms", "decorative_drops"}
for rows in runs[1:] + [read("film"),read("axis")]:
    for a,b in zip(ref,rows):
        for key in keys:
            if a[key] != b[key]:
                raise ValueError(f"frame {a['frame']}: {key} differs")
print("Three timing runs + both captures: identical simulation columns at CSV precision.")
print("max pressure relative residual", max(a["true_rel"] for a in ref))
print("max discrete divergence",max(a["max_div"] for a in ref))
print("last cumulative pre-correction error",ref[-1]["volume_before_shift_sum"])
print("first/last time (ms)",ref[0]["time_ms"],ref[-1]["time_ms"])
print("last rim radius / height (mm)",ref[-1]["rimR"]*3,ref[-1]["rimH"]*3)
