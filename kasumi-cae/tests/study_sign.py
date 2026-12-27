"""Enumerate the cylinder search, recording failures and every tested contrast."""

import argparse
import csv
import json
import sys
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from solvers.certify import archive, contrast, replay
from solvers.geometry import channel
from solvers.laminar import Flow


def directions():
    return [
        (i, j)
        for i, j in product(range(4), range(-3, 4))
        if gcd(i, j) == 1 and (i or j > 0)
    ]


def scan(folder):
    folder.mkdir(parents=True, exist_ok=False)
    grid = product(
        [3, 4, 5, 6, 7], [0.9, 0.85, 0.7, 0.45, 0.25], [20.0, 80.0], [0.49, 0.51, 0.475]
    )
    fail = passed = flips = 0
    with (
        (folder / "cases.csv").open("w") as out,
        (folder / "contrasts.csv").open("w") as probes,
    ):
        cases = csv.writer(out, lineterminator="\n")
        goals = csv.writer(probes, lineterminator="\n")
        cases.writerow(
            [
                "id",
                "res",
                "size",
                "ReH",
                "cy",
                "cells",
                "outcome",
                "x_offset",
                "y_offset",
                "reversals",
            ]
        )
        goals.writerow(
            [
                "id",
                "x",
                "y",
                "lower",
                "upper",
                "applied_lower",
                "applied_upper",
                "reversal",
            ]
        )
        for t, (n, D, re, y) in enumerate(grid):
            p = {
                "shape": "circle",
                "height": 1.0,
                "length": 2.0,
                "resolution": n,
                "width": 1.0,
                "size": D,
                "cx": 1.0,
                "cy": y,
                "cz": 0.5,
            }
            row = [t, n, D, re, y]
            try:
                mesh = channel(p)
                case = Flow(mesh.grid, mesh.inlet, re, mesh.area).solve()
            except (ValueError, RuntimeError) as exc:
                fail += 1
                cases.writerow([*row, "", str(exc), "", "", ""])
                print("Rejected", t, exc, flush=True)
                continue
            tmp = folder / "last"
            tmp.mkdir(exist_ok=True)
            archive(case, tmp, moments=False)
            r = replay(tmp)
            offsets = [
                float(Fraction(int(x), int(r["scale"]))) for x in r["lift_offsets"][2:]
            ]
            hit = 0
            for i, j in directions():
                key = {"force_x": i, "force_y": j}
                a, b = contrast(r, key)
                c, d = contrast(r, key, lift=True)
                if not (b - a == d - c and a <= b):
                    raise ArithmeticError("Broken offset invariance")
                flip = (a > 0 and d < 0) or (c > 0 and b < 0)
                # CSV is for inspection only. The decision uses the exact endpoints.
                goals.writerow(
                    [t, i, j, float(a), float(b), float(c), float(d), int(flip)]
                )
                if flip:
                    print("Reversal", t, i, j, float(a), float(c), flush=True)
                    hit += 1
            if hit:
                tag = folder / str(t)
                tmp.rename(tag)
                (tag / "parameters.json").write_text(
                    json.dumps(dict(p, Re=re), indent=2) + "\n"
                )
            flips += hit
            passed += 1
            cases.writerow([*row, mesh.grid.m, "solved", *offsets, hit])
            out.flush()
            probes.flush()
    print(
        "Solved",
        passed,
        "rejected",
        fail,
        "contrasts",
        passed * len(directions()),
        "reversals",
        flips,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="a new directory")
    scan(parser.parse_args().output)
