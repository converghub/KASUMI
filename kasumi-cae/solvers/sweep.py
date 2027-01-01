"""Reproducible tetrahedral benchmark and matched counterfactual runs.

Run in kasumi-cae with build/runtime/bin/python -m solvers.sweep --help.
Intervals and error radii refer to the ordered discrete problem. The
browser view is a rounded visualization and is never used as solver input.
"""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from .coupled_grid import GAS, SOLID, WATER
from .sweep_box import BITS, ONE, Box
from .sweep_kernel import cross, dot, gradient
from .sweep_mesh import build
from .sweep_state import State, bounds
from .sweep_view import page

KEYS = [
    "shape",
    "size",
    "thickness",
    "span",
    "angle",
    "pitch",
    "cx",
    "cy",
    "cz",
    "fill",
    "density",
    "modulus",
    "slip",
    "drag",
    "swirl",
    "grid",
]
BASE = Path(__file__).resolve().parents[1] / "examples" / "receiver" / "case.json"


def parameters(path=None):
    if path is not None and path.is_dir():
        path = path / "case.json"
    raw = (path or BASE).read_text(encoding="utf8")
    source = json.loads(raw)
    if source["model"] != "coupled" or source["parameters"]["shape"] not in (
        "sphere",
        "cuboid",
        "solid",
    ):
        raise ValueError(
            "a coupled sphere, cuboid or single imported solid case is required"
        )
    p = {k: source["parameters"][k] for k in KEYS}
    if path is None:
        p.update(grid=4, size=0.6, cx=1, cy=0.5)
    else:
        # Keep decimal physical inputs exact even when a case specifies
        # more significant digits than a machine floating-point number.
        if p["shape"] == "solid":
            import project

            name = project.geometry(p, *project.read_geometry(path.parent, source))
            p["_geometry"] = str(path.parent / name)
            p["geometry_sha256"] = source["geometry_sha256"]
        exact = json.loads(raw, parse_float=str)["parameters"]
        for key in ("density", "modulus", "slip", "drag", "swirl"):
            p[key] = str(Q(str(exact[key])))
    return p


def curl(s, t, J):
    """Norm of curl in the current element using Dv F^-1."""
    F = gradient(s.mesh, t, s.q)
    V = gradient(s.mesh, t, s.v, False)
    cof = [cross(F[(i + 1) % 3], F[(i + 2) % 3]) for i in range(3)]
    return (
        sum(
            (dot(V[j], cof[i]) - dot(V[i], cof[j])).square()
            for i, j in [(0, 1), (1, 2), (2, 0)]
        ).sqrt()
        / J
    )


def decimal_bound(ticks, *, upward=True):
    # Round outwards before encoding to JSON. Never parse bounds as floats.
    if not ticks:
        return "0"
    exp = len(str(ticks)) - len(str(ONE)) - 5
    unit = Q(10) ** exp
    count = -(-Q(ticks, ONE) // unit) if upward else Q(ticks, ONE) // unit
    digits = str(count)
    return digits[:1] + "." + digits[1:] + "e" + str(exp + len(digits) - 1)


def mid(ab):
    return Box(*ab).float()


def view(s, report, volumes, vorticity):
    mesh = s.mesh
    loss = []
    fluid = (GAS, WATER)
    # Visual placement only. Restrict interior losses to their own material.
    for entries, allowed in zip(
        s.local, [(GAS,), fluid, fluid, (SOLID,), (*fluid, SOLID)], strict=True
    ):
        amounts = [0.0] * len(mesh.tets)
        for i, e in enumerate(entries):
            if e.hi == 0:
                continue
            cells = [t for t, _ in s.inc[i] if mesh.phase[t] in allowed]
            if not cells:
                raise ArithmeticError("no eligible incident material for heat display")
            share = e.float() / s.scale / len(cells)
            for t in cells:
                amounts[t] += share
        loss.append(amounts)
    return {
        "t": s.number / s.step,
        "x": [
            [x / mesh.n + s.q[3 * i + j].float() for j, x in enumerate(xyz)]
            for i, xyz in enumerate(mesh.nodes)
        ],
        "v": [[x.float() for x in s.v[i : i + 3]] for i in range(0, len(s.v), 3)],
        "J": [x.float() for x in volumes],
        "curl": [x.float() for x in vorticity],
        "heat": loss,
        "mach": [None if x.lo == 0 < x.hi else x.float() for x in s.mach],
        "summary": {
            **{k: mid(report[k]) for k in ("energy", "input", "rev")},
            "heat": [mid(x) for x in report["heat"]],
            "defect": decimal_bound(report["trial_work_upper"]),
            "error": decimal_bound(report["max_v_radius"]),
            "row": decimal_bound(report["row_upper"]),
            "closure": decimal_bound(max(map(abs, report["closure"]))),
        },
    }


def witness(indices, left, right):
    def compare(a):
        x, y = left[a], right[a]
        return (max(0, x.lo - y.hi, y.lo - x.hi), a)

    gap, a = max((compare(a) for a in indices), default=(0, None))
    return (
        None
        if a is None
        else {
            "index": a,
            "main": bounds(left[a]),
            "control": bounds(right[a]),
            "gap": gap,
        }
    )


def compare(s, z):
    """One guaranteed lower gap per observable. Only pure nodes count for
    each phase, excluding shared nodes on the interface."""
    mesh = s.mesh
    phases = [{mesh.phase[t] for t, _ in row} for row in s.inc]
    result = {
        name: witness((a for a in mesh.active if phases[a // 3] == {k}), s.v, z.v)
        for k, name in ((GAS, "gas"), (WATER, "water"), (SOLID, "solid"))
    }
    result["surface"] = witness((3 * i + 1 for i in mesh.surface), s.q, z.q)
    result["mach"] = witness(range(len(mesh.nodes)), s.mach, z.mach)
    result["heat"] = [
        witness([c], [x / s.scale for x in s.heat], [x / z.scale for x in z.heat])
        for c in range(5)
    ]
    return result


def difference(xs, ys):
    delta = [x - y for x, y in zip(xs, ys, strict=True)]
    return [max(max(0, x.lo, -x.hi) for x in delta), max(x.mag for x in delta)]


def run(
    p,
    steps=6,
    step=64,
    speed=Q(1, 2),
    gain=Q(8),
    controls=False,
    display=False,
    refine=False,
):
    if type(steps) is not int or steps < 1:
        raise ValueError("at least one full sweep required")
    mesh = build(p)
    if "_geometry" in p:
        import project

        if project.digest(p["_geometry"]) != p["geometry_sha256"]:
            raise ValueError("geometry changed during meshing")
    s = State(mesh, p, step, speed, gain)
    record = {
        "model": "sweep-1",
        "parameters": {key: value for key, value in p.items() if key != "_geometry"},
        "speed": str(speed),
        "gain": str(gain),
        "denominator": step,
        "bits": BITS,
        "nodes": len(mesh.nodes),
        "elements": len(mesh.tets),
        "active": len(mesh.active),
        "pairs": len(mesh.edges),
        "frames": [],
        "controls": {},
    }
    data = {
        "n": mesh.n,
        "nodes": [[v / mesh.n for v in x] for x in mesh.nodes],
        "tets": mesh.tets,
        "phase": mesh.phase,
        "ports": [i for i, x in enumerate(mesh.port) if x],
        "surface": mesh.surface,
        "frames": [],
    }
    for i in range(steps + 1):
        if i:
            s.advance()
        row, volumes = s.report()
        rotation = [curl(s, t, J) for t, J in enumerate(volumes)]
        row["gas_curl_lower"] = max(
            x.lo for x, k in zip(rotation, mesh.phase, strict=True) if k == GAS
        )
        record["frames"].append(row)
        if display:
            data["frames"].append(view(s, row, volumes, rotation))
    if controls:
        for name, params, wind, feedback in [
            ("no_shear", dict(p, modulus=0), speed, gain),
            ("no_swirl", dict(p, swirl=0), speed, gain),
            ("no_feedback", p, speed, Q(0)),
            ("stationary_inlet", p, Q(0), gain),
        ]:
            z = State(mesh, params, step, wind, feedback)
            for _ in range(steps):
                z.advance()
            record["controls"][name] = {
                "final": z.report()[0],
                "witness": compare(s, z),
            }
        data["gaps"] = {}
        for name, result in record["controls"].items():
            test = result["witness"]
            data["gaps"][name] = [
                decimal_bound(test[k]["gap"], upward=False) if test[k] else None
                for k in ("gas", "water", "solid", "surface", "mach")
            ] + [decimal_bound(w["gap"], upward=False) for w in test["heat"]]
    if refine:
        fine = State(mesh, p, step * 2, speed, gain)
        for _ in range(steps * 2):
            fine.advance()
        last, small = fine.report()
        diff = {
            "q": difference(s.q, fine.q),
            "v": difference(s.v, fine.v),
            "J": difference(volumes, small),
            "heat": difference(
                [x / s.scale for x in s.heat], [x / s.scale for x in fine.heat]
            ),
        }
        record["refinement"] = {"final": last, "difference": diff}
        data["difference"] = {name: mid(pair) for name, pair in diff.items()}
    return record, data, s


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--case",
        type=Path,
        help="read a coupled case folder or JSON, including its linked solid",
    )
    ap.add_argument(
        "--speed",
        type=Q,
        default=Q(1, 2),
        help="incident velocity divided by upstream sound speed",
    )
    ap.add_argument("--steps", type=int, default=6)
    ap.add_argument("--denominator", type=int, default=64, help="inverse time step")
    ap.add_argument("--gain", type=Q, default=Q(8), help="nonnegative heating feedback")
    ap.add_argument(
        "--controls",
        action="store_true",
        help="four matched runs, one parameter removed each time",
    )
    ap.add_argument(
        "--out",
        type=Path,
        help="create a fresh directory with JSON, final field intervals and offline HTML",
    )
    ap.add_argument(
        "--refine",
        action="store_true",
        help="compare with twice as many half steps at the same final time",
    )
    args = ap.parse_args()
    if args.out and args.out.exists():
        ap.error("--out requires a new directory")
    try:
        r, data, s = run(
            parameters(args.case),
            args.steps,
            args.denominator,
            args.speed,
            args.gain,
            args.controls,
            bool(args.out),
            args.refine,
        )
    except (ValueError, ArithmeticError, KeyError, OSError, TypeError) as exc:
        ap.error(str(exc))
    encoded = json.dumps(
        r, ensure_ascii=False, allow_nan=False, sort_keys=True, indent=2
    )
    if args.out:
        text = page(data)
        args.out.mkdir(parents=True)
        (args.out / "sweep.json").write_text(encoded + "\n", encoding="utf8")
        (args.out / "sweep.html").write_text(text, encoding="utf8")
        fields = {
            "bits": BITS,
            "q": list(map(bounds, s.q)),
            "v": list(map(bounds, s.v)),
            "J": list(map(bounds, s.observe()[0])),
        }
        (args.out / "fields.json").write_text(
            json.dumps(fields) + "\n", encoding="utf8"
        )
    else:
        print(encoded)


if __name__ == "__main__":
    main()
