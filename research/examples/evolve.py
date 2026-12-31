"""WP 43. Bound all three reconstructed energy fields on a space-time grid."""
import argparse
from bisect import bisect_right
import csv
from fractions import Fraction as Q
from itertools import product
import json
from math import prod
from pathlib import Path

HEADER = ("t", "x", "y", "z", "amplitude")
BOX = ((0, 1), (-1, 1), (-1, 1), (-1, 1))


def number(s):
    try:
        return Q(s)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"expected a rational number, got {s!r}") from exc


def grid(reader):
    rows = csv.reader(reader, strict=True)
    if tuple(next(rows, ())) != HEADER:
        raise ValueError(f"expected {','.join(HEADER)}")
    data = {}
    for row in rows:
        if len(row) != len(HEADER):
            raise ValueError(f"row {rows.line_num} needs five fields")
        *coords, value = map(number, row)
        key = tuple(coords)
        if key in data:
            raise ValueError(f"duplicate coordinate at row {rows.line_num}")
        data[key] = value
    axes = [sorted(set(a)) for a in zip(*data)]
    if len(axes) != 4 or any((a[0], a[-1]) != edge for a, edge in zip(axes, BOX)):
        raise ValueError("axes must cover exactly [0,1] times [-1,1]^3")
    # This count and uniqueness suffice without materializing a sparse tensor.
    if prod(map(len, axes)) != len(data):
        raise ValueError("missing vertices of the Cartesian grid")
    return axes, data


def interpolate(axes, data, point, shear=None):
    rate, velocity = shear or (Q(0), Q(0))
    t, x, y, w = point
    label = (t, x - (velocity + rate*y)*t, y, w)
    factors = []
    for axis, x in zip(axes, label, strict=True):
        if not axis[0] <= x <= axis[-1]:
            raise ValueError("point outside the grid")
        i = min(bisect_right(axis, x), len(axis) - 1)
        a, b = axis[i-1], axis[i]
        w = (x-a) / (b-a)
        factors.append(((a, 1-w), (b, w)))
    z = sum(data[tuple(x for x, _ in node)] * prod(w for _, w in node)
            for node in product(*factors))
    beta = prod(1-x*x for x in label[1:])
    increment = beta*z*z
    heat = rate*rate*t
    power = 2*beta*abs(z)
    return {"point": point, "materialPoint": label, "amplitude": z,
            "energies": [1 + increment + heat, 4 - increment + heat, 1 + heat],
            "exchange": [power, -power, Q(0)]}


def report(axes, data, point=None, shear=None):
    d = max(abs(z - t - Q(1, 2)) for (t, *_), z in data.items())
    result = {"model": "WP43 halfSeed", "vertices": len(data),
              "cells": prod(len(a)-1 for a in axes),
              "amplitudeBound": d, "uniformEnergyBound": d*(3+d),
              "uniformExchangeBound": 2*d}
    if shear is not None:
        result.update(shearRate=shear[0], translationSpeed=shear[1])
    if point is not None:
        result.update(interpolate(axes, data, point, shear))
    return result


def lit(x):
    if x.denominator == 1:
        return f"({x.numerator})"
    return f"({x.numerator} / {x.denominator})"


def lean_case(axes, data):
    """Emit a checked table, an explicit proof of coverage and a uniform bound."""
    bounds = report(axes, data)
    cells = list(product(*(range(len(a)-1) for a in axes)))
    index = {c: j for j, c in enumerate(cells)}
    out = ["import evolve_grid", "import evolve_shear", "", "noncomputable section",
           "namespace Kasumi.Evolve.Case",
           "open Coupled General General.Thermal Grid Moving", ""]
    d, r = lit(bounds["amplitudeBound"]), lit(bounds["uniformEnergyBound"])

    def entries(axis, coords):
        if axis == 4:
            return lit(data[coords])
        lo, hi = edges[axis]
        var = "tabc"[axis]
        upper = entries(axis+1, coords+(hi,))
        lower = entries(axis+1, coords+(lo,))
        if lower == upper:
            return lower
        pad = "  " * (axis + 2)
        return f"(if {var} then {upper}\n{pad}else {lower})"

    for j, cell in enumerate(cells):
        edges = [(a[i], a[i+1]) for a, i in zip(axes, cell)]
        span = ",\n            ".join(f"⟨{lit(l)}, {lit(h)}, by norm_num⟩" for l, h in edges)
        out.extend([f"def tile{j} : Cell where", f"  span := ![{span}]",
                    f"  data t a b c := {entries(0, ())}", "",
                    f"theorem certified{j} : tile{j}.certified {d} := by",
                    "  intro t a b c",
                    "  cases t <;> cases a <;> cases b <;> cases c <;>",
                    f"    norm_num [tile{j}, Edge.atEnd, abs_of_nonneg, abs_of_nonpos]", ""])
    names = ", ".join(f"tile{j}" for j in range(len(cells)))
    out.extend([f"def tiles : Fin {len(cells)} → Cell := ![{names}]", "",
                f"theorem valid (j : Fin {len(cells)}) : (tiles j).certified {d} := by",
                "  fin_cases j"])
    out.extend(f"  · exact certified{j}" for j in range(len(cells)))
    out.extend(["", "theorem cover (x : X) (hx : x ∈ box) :",
                "    ∃ j, (tiles j).contains x := by",
                "  have t := hx.1", "  have u := hx.2.1"])
    for i in range(1, 4):
        out.append(f"  have h{i} : -1 ≤ x {i} ∧ x {i} ≤ 1 := abs_le.mp (hx.2.2 {i-1})")

    def split(axis, cell, indent):
        if axis == 4:
            j = index[cell]
            out.extend([indent+f"refine ⟨{j}, ?_⟩", indent+f"change tile{j}.contains x",
                        indent+"intro k", indent+"fin_cases k"])
            for k, slot in enumerate(cell):
                a, b = axes[k][slot:slot+2]
                out.append(indent+f"· change {lit(a)} ≤ x {k} ∧ x {k} ≤ {lit(b)}")
                lo = f"le_of_not_ge h{k}_{slot-1}" if slot else (f"h{k}.1" if k else "t")
                hi = f"h{k}_{slot}" if slot < len(axes[k])-2 else (f"h{k}.2" if k else "u")
                out.append(indent+f"  exact ⟨{lo}, {hi}⟩")
            return
        a = axes[axis]
        for i in range(len(a)-2):
            out.append(indent+f"by_cases h{axis}_{i} : x {axis} ≤ {lit(a[i+1])}")
            out.append(indent+"·")
            split(axis+1, cell+(i,), indent+"  ")
        split(axis+1, cell+(len(a)-2,), indent)

    split(0, (), "  ")
    out.extend(["", "theorem guarantee :", "    ∃ p, Seeded halfSeed p ∧",
                "      ∀ v, Seeded halfSeed v → ∀ i, ∀ x ∈ box, ∀ j, (tiles j).contains x →",
                f"        |reconstructed (tiles j).interpolate i x - (v.field () i).e x| ≤ {r} := by",
                "  refine ⟨_, started (constant_schedule (by norm_num : (0:ℝ) ≤ 1/2)), ?_⟩",
                "  intro v hv i x hx j hj",
                "  exact (cell_energy hv (valid j) i hx hj).trans (by norm_num)",
                "",
                "theorem guarantee_moving (a U : ℝ) :",
                "    (∃ w, Data a U halfSeed w) ∧",
                "    ∀ w, Data a U halfSeed w → ∀ x ∈ zone a U,",
                "      (∃ j, (tiles j).contains (back a U x)) ∧",
                "      ∀ j, (tiles j).contains (back a U x) → ∀ i,",
                "        accuracy (physical a U (squareField (tiles j).interpolate))",
                f"          (physical a U w) i x {d} := by",
                "  have hs : Schedule halfSeed := constant_schedule (by norm_num : (0:ℝ) ≤ 1/2)",
                "  have hd : seedDense halfSeed := seed_constant (by norm_num : (0:ℝ) < 1/2)",
                "  refine ⟨(moving_ibvp a U hs).1, ?_⟩",
                "  intro w hw x hx",
                "  refine ⟨cover _ hx, ?_⟩",
                "  intro j hj",
                "  exact moving_state a U hs (fun _ _ => le_rfl) hd hw hx",
                "    (cell_amplitude (valid j) hj)",
                "", "end Kasumi.Evolve.Case"])
    anchors = [f"certified{j}" for j in range(len(cells))]
    anchors += ["valid", "cover", "guarantee", "guarantee_moving"]
    out.extend("#print axioms Kasumi.Evolve.Case." + name for name in anchors)
    return "\n".join(out)+"\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path)
    parser.add_argument("--at", nargs=4, metavar=("T", "X", "Y", "Z"))
    parser.add_argument("--shear", nargs=2, metavar=("A", "U"),
                        help="material grid, Eulerian --at point, velocity (U + A*y, 0, 0)")
    parser.add_argument("--lean", type=Path, help="write proof source to a new file")
    args = parser.parse_args(argv)
    try:
        with args.csv.open(encoding="utf-8", newline="") as f:
            axes, data = grid(f)
        point = list(map(number, args.at)) if args.at else None
        shear = tuple(map(number, args.shear)) if args.shear else None
        result = report(axes, data, point, shear)
        if args.lean:
            proof = lean_case(axes, data)
            with args.lean.open("x", encoding="utf-8") as f:
                f.write(proof)
    except (OSError, ValueError, csv.Error) as exc:
        parser.error(str(exc))
    print(json.dumps(result, default=str, indent=2))


if __name__ == "__main__":
    main()
