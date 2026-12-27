"""Mesh study with every acceptance criterion retained, including misses."""

import argparse
import csv
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from solvers.certify import replay
from solvers.steady import SPECS, solve


def steps():
    for level in range(4):
        yield "dfg", "aero", 0, 5, level
    for res in [4, 8, 16]:
        yield "heat", "thermal", 3, res, 0
    for i in range(4):
        for res in (3, 5, 7):
            yield ["round", "parallel", "square", "annular"][i], "pipe", i, res, 0
    for i in [2, 3]:
        for res in (4, 5, 6):
            yield ("sphere" if i == 2 else "cuboid"), "aero", i, res, 0


def local_steps():
    for preset, label in [(2, "sphere"), (3, "cuboid")]:
        for size in [1.5, 2.0, 2.5, 3.0, 4.0, 5.0]:
            yield f"{label}-x{size:g}", "aero", preset, 4, 0, size


def edge_steps():
    for face, edge in [
        (2.0, 3.0),
        (2.5, 2.0),
        (2.0, 2.0),
        (1.5, 3.0),
        (1.0, 5.0),
        (3.0, 1.5),
    ]:
        yield f"edge-f{face:g}-e{edge:g}", "aero", 3, 4, 0, face, edge


def cad_steps():
    for face, edge in [(1.0, 1.0), (1.0, 2.0), (1.5, 2.0), (1.0, 3.0), (1.5, 3.0)]:
        yield f"bevel-f{face:g}-e{edge:g}", "aero", 5, 4, 0, face, edge


def run(output, local=False, edges=False, cad=False):
    output.mkdir(parents=True)
    rows = []
    misses = 0
    cases = local_steps() if local else ((*row, 1.0) for row in steps())
    trials = edge_steps() if edges else ((*row, 1.0) for row in cases)
    if cad:
        trials = cad_steps()
    for tag, key, number, res, level, factor, edge in trials:
        name = f"{tag}-{res}-{level}"
        spec = SPECS[key]
        p = {row[0]: row[3] for row in spec["parameters"]}
        p.update(spec["presets"][number]["values"])
        p.update(resolution=res, levels=level, surface_refine=factor, edge_refine=edge)
        row = {"case": name}
        payload = {"model": key, "parameters": dict(p)}
        if cad:
            payload["geometry"] = "examples/bevel.obj"
            p["_geometry"] = str(
                Path(__file__).resolve().parents[1] / payload["geometry"]
            )
        with TemporaryDirectory(dir=output) as job:
            try:
                report = solve(key, p, Path(job), lambda *_: None)
                replay(job)
                replay(job, moments=True)
            except (ValueError, RuntimeError, ArithmeticError) as e:
                row["status"] = "error"
                payload["error"] = str(e)
                misses += 1
            else:
                payload.update(
                    {
                        k: report[k]
                        for k in [
                            "metrics",
                            "checks",
                            "certificate",
                            "recovered",
                            "temperature_range",
                        ]
                    }
                )
                missed = [
                    a[0]
                    for a in report["checks"]
                    if not (a[1] <= a[3] if a[2] == "<=" else a[1] >= a[3])
                ]
                misses += bool(missed)
                row["status"] = "miss" if missed else "ok"
                row.update({a[0]: a[-1] for a in report["metrics"]})
                row["stress_gap_pct"] = next(
                    (a[1] for a in report["checks"] if a[0].startswith("弱形式")), None
                )
        (output / (name + ".json")).write_text(
            json.dumps(payload, ensure_ascii=False, indent=2, allow_nan=False) + "\n"
        )
        rows.append(row)
        print(
            name,
            row["status"],
            row.get("cells"),
            row.get("cd"),
            row.get("stress_gap_pct"),
            row.get("rms"),
            row.get("dp_gap"),
            payload.get("error", ""),
            flush=True,
        )
    cols = [
        "case",
        "status",
        "cells",
        "cd",
        "cl",
        "tap",
        "stress_gap_pct",
        "dfg_cd",
        "dfg_cl",
        "dfg_tap",
        "dp",
        "theory",
        "dp_gap",
        "qvisc",
        "wall_exact",
        "rms",
        "div_old",
        "div_new",
        "projection_bound",
        "force_x",
        "lift_force_x",
        "p2_force_x",
        "p2_input",
        "p2_actual",
    ]
    with (output / "results.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, cols, extrasaction="ignore", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    print(len(rows) - misses, "met all targets,", misses, "missed or rejected")
    return int(bool(misses))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="a new directory")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--local", action="store_true")
    group.add_argument("--edges", action="store_true")
    group.add_argument("--cad", action="store_true")
    args = parser.parse_args()
    raise SystemExit(run(args.output, args.local, args.edges, args.cad))
