"""Reproduce a sequence of certificate widths for the same CPU/GPU inputs."""
from __future__ import annotations

import argparse
import csv
import json
import statistics
import tempfile
import time
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from cascade_wall_ledger import EXE, contrast, create, ensure_native, velocity_caps, verify, verify_orders


def midpoint(bounds):
    l, r = map(F, bounds)
    return (r + l) / 2


def width(bounds):
    l, r = map(F, bounds)
    return r - l


def observe(exe, snapshot, folder, steps, mode):
    t0 = time.perf_counter()
    res, log, native_time = create(exe, snapshot, folder, steps, mode)
    t1 = time.perf_counter()
    again, replay_time = verify(exe, snapshot, folder)
    t2 = time.perf_counter()
    if res != again:
        raise ValueError("generation differs from replay")
    fixed, regions = res["fixed"], res["regions"]
    diag = res["ellipse"]
    a, b, c = map(F, diag["gram"])
    # Sum of the widths obtained by separately controlling the squared
    # normal components for v and v-u, with the same two trials.
    separate = (a + b) / 2
    # Rounding the square root upwards may add at most one dyadic step.
    if width(regions["stored_error_sq"]) > separate + F(1, 1 << 96):
        raise ValueError("the polar estimate widened beyond rounding")
    summary = {
        "name": snapshot.stem, "mode": mode, "steps": steps,
        **res["grid"], "sign": res["sign"],
        "kinetic": float(midpoint(regions["kinetic_excess"])),
        "kinetic_width": float(width(regions["kinetic_excess"])),
        "pressure": float(midpoint(regions["pressure_error_sq"])),
        "storage": float(F(fixed["storage_energy_shift"])),
        **{name+"_work": float(F(stage["work"])) for name, stage in res["stages"].items()},
        **{name+"_sign": stage["sign"] for name, stage in res["stages"].items()},
        "distance": float(midpoint(regions["stored_error_sq"])),
        "distance_width": float(width(regions["stored_error_sq"])),
        "separate_width": float(separate),
        "correlation": float(c)/(float(a*b)**.5) if a*b else 0.,
        "make_native_s": native_time, "replay_native_s": replay_time,
        "make_total_s": t1 - t0, "replay_total_s": t2 - t1,
        "witness_bytes": (folder / "trial.q48").stat().st_size,
    }
    return res, summary, log


def summarize(records, orders, sequence):
    grouped = {}
    lookup = {}
    for cap, mode in sequence:
        subset = [r["certificate"] for r in records
                  if r["steps"] == cap and r["certificate"]["mode"] == mode]
        grouped[f"{cap}_{mode}"] = {
            "signs": dict(Counter(r["sign"] for r in subset)),
            "kinetic_width_max": str(max(width(r["regions"]["kinetic_excess"]) for r in subset)),
            "distance_width_max": str(max(width(r["regions"]["stored_error_sq"]) for r in subset)),
            "rounded_rhs_count": sum(r["grid"]["rounded_rhs"] for r in subset),
        }
    for row in records:
        r = row["certificate"]
        lookup[row["name"], row["steps"], r["mode"]] = r
    factors = []
    signatures, velocity = {}, {}
    for row in orders:
        name = row["name"]
        f = lookup[(name, *sequence[-1])]
        velocity[name] = velocity_caps(f)
        pressure = list(map(F, f["regions"]["pressure_error_sq"]))
        psign = ("positive" if pressure[0] > 0 else "zero" if pressure[1] == 0 else "unresolved")
        signatures[name] = [psign] + [f["stages"][k]["sign"]
                                      for k in ("sub32", "add32", "save16")]
        single, dual = lookup.get((name, 4, "single")), lookup.get((name, 4, "dual"))
        if single and dual:
            base = width(dual["regions"]["stored_error_sq"])
            if base:
                factors.append(width(single["regions"]["stored_error_sq"])/base)
    return {
        "settings": grouped,
        "final_velocity_upper": velocity,
        "signs_final_pressure_sub32_add32_save16": signatures,
        "width_ratio_single_dual_4_range": ([str(min(factors)), str(max(factors))] if factors else []),
        "uniform_axis_order_forced": [o["name"] for o in orders
                                      if o["audit"]["uniform_axis_order_forced"]],
        "per_face_reversal": [o["name"] for o in orders if o["audit"]["per_face_reversal"]],
    }


def contrasts(records):
    # D - 2K = -2 <Pu, v - c0>. Compare the storage error along
    # the exact projected velocity with and without joint information.
    return [
        {"name": row["name"], "steps": row["steps"], "mode": row["certificate"]["mode"],
         "sha256": row["certificate"]["sha256"],
         "support": contrast(row["certificate"], -1, 1)}
        for row in records
    ]


def run(exe, inputs, out, sequence, keep=False, keep_final=False):
    if not inputs or not sequence:
        raise ValueError("at least one snapshot and one trial required")
    out.mkdir(parents=True, exist_ok=False)
    rows, records, orders = [], [], []
    for snap in inputs:
        all_bounds = {}
        for steps, mode in sequence:
            with tempfile.TemporaryDirectory(dir=out) as tmp:
                save = keep or (keep_final and (steps, mode) == sequence[-1])
                folder = (out if save else Path(tmp)) / f"{snap.stem}-{mode}-{steps}"
                report, row, log = observe(exe, snap, folder, steps, mode)
                if (steps, mode) == sequence[-1]:
                    audit, _ = verify_orders(exe, snap, folder)
                    if audit["sha256"] != report["sha256"]:
                        raise ValueError("changed order input")
                    orders.append({"name": snap.stem, "audit": audit})
            for key, bounds in report["regions"].items():
                lo, hi = map(F, bounds)
                if key in all_bounds:
                    lo = max(lo, all_bounds[key][0])
                    hi = min(hi, all_bounds[key][1])
                if hi < lo:
                    raise ValueError(f"disjoint certificates for {snap.name} {key}")
                all_bounds[key] = lo, hi
            rows.append(row)
            records.append({"name": snap.stem, "steps": steps, "trial": log, "certificate": report})
            print(snap.stem, steps, mode, report["sign"], "%.6g" % row["kinetic"],
                  "%.2g" % row["kinetic_width"], "%.2g" % row["distance_width"], flush=True)
    with (out / "measurements.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    (out / "claims.json").write_text(json.dumps(records, sort_keys=True, indent=2)+"\n")
    (out / "orders.json").write_text(json.dumps(orders, sort_keys=True, indent=2)+"\n")
    (out / "contrasts.json").write_text(json.dumps(contrasts(records), sort_keys=True, indent=2)+"\n")
    summary = summarize(records, orders, sequence)
    (out / "summary.json").write_text(json.dumps(summary, sort_keys=True, indent=2)+"\n")
    for cap, label in sequence:
        selected = [r for r in rows if r["steps"] == cap and r["mode"] == label]
        print(cap, label, "median total seconds",
              statistics.median(r["make_total_s"] for r in selected),
              statistics.median(r["replay_total_s"] for r in selected))
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path, help="directory containing .wall snapshots")
    p.add_argument("output", type=Path, help="fresh directory")
    p.add_argument("--keep", action="store_true", help="retain Q48 files for individual checking")
    p.add_argument("--keep-final", action="store_true", help="retain only the final pairs")
    p.add_argument("--exe", type=Path, default=EXE)
    p.add_argument("--final", action="store_true", help="last trial only")
    args = p.parse_args()
    seq = [(0, "single"), (4, "single"), (4, "dual"), (16, "dual")]
    run(ensure_native(args.exe), sorted(args.input.glob("*.wall")), args.output,
        seq[-1:] if args.final else seq, args.keep, args.keep_final)


if __name__ == "__main__":
    main()
