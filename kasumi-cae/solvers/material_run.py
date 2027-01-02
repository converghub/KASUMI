"""Compute a 3D affine trial, certify its state, and audit both energy ledgers."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from flint import ctx

from .driven import encode
from .material_box import HEATS, RADIUS, SCALE, ball, decode, det, solve
from .material_domain import cube_cells, domain, skew_cells
from .material_enclosure import certify, ticks


def balance(knots, cells, strength):
    """Signed residuals at the dyadic knots, in units of 10^-12."""
    body = domain(cells)

    def books(row):
        f, v, z = row[:9], row[9:18], row[18:]
        j = det(f)
        total = ball(sum(body.volumes))
        norm = sum(x * x for x in f)
        kinetic = (
            sum(
                ball(body.moment[3 * i + k]) * v[s + i] * v[s + k]
                for s in (0, 3, 6)
                for i in range(3)
                for k in range(3)
            )
            / 2
        )
        stored = total / 8 * (j + 1 / j) + ball(body.volumes[2]) * norm * (
            norm / 3 - j.root(3) ** 2
        )
        discrepancy = kinetic + stored + sum(z[:6]) - z[6]
        extra = ball(strength) * total * (j - 1) ** 4 / j**3
        return discrepancy, extra

    with ctx.workprec(144):
        initial, base = books(decode(knots[0][0]))
        ledger = []
        for y, _ in knots:
            en, g = books(decode(y))
            diff = en - initial
            ledger.append(
                [[ticks(x, False), ticks(x)] for x in (diff, g, diff + g - base)]
            )
        return ledger


def experiment(
    cells, steps=64, strength=Q(1, 16384), wind=Q(3, 2), end=Q(1, 8), radius=RADIUS
):
    cells = list(cells)
    args = {"cells": cells, "wind": wind, "end": end}
    knots = solve(steps, strength, **args)
    proof = certify(knots, strength, radius=radius, **args)
    return {
        "knots": knots,
        "certificate": proof,
        "balances": balance(knots, cells, strength),
    }


def reference_mesh(cells):
    return [[kind, [[str(x) for x in v] for v in vertices]] for kind, vertices in cells]


def parse_mesh(rows):
    def coord(x):
        if type(x) not in (str, int):
            raise TypeError("write non-integer coordinates as rational strings")
        return Q(x)

    return [
        (kind, tuple(tuple(map(coord, p)) for p in vertices)) for kind, vertices in rows
    ]


def study(meshes, cases):
    results = []
    for name, key, params in cases:
        item = experiment(meshes[key], **params)
        item.update(name=name, mesh=key)
        results.append(item)
    return {
        "model": "affine-9",
        "knot_scale": SCALE,
        "heat": HEATS,
        "meshes": {k: reference_mesh(v) for k, v in meshes.items()},
        "runs": results,
    }


def examples():
    meshes = {"cube": cube_cells(), "skew": skew_cells()}
    return study(
        meshes,
        [
            ("中央の固体  ·  M₀ = 2", "cube", {}),
            ("傾斜した三相  ·  M₀ = 2", "skew", {}),
            ("補助応力なし  ·  M₀ = 2", "cube", {"strength": 0}),
            ("圧縮の開始  ·  風速 0.49", "cube", {"wind": Q(49, 100)}),
            ("入口が離れる場合  ·  風速 0", "cube", {"wind": 0}),
            ("短時間の衝撃  ·  M₀ = 20", "cube", {"wind": Q(69, 5), "end": Q(1, 2048)}),
            ("中央の固体  ·  16 分割", "cube", {"steps": 16, "strength": Q(1, 1024)}),
            ("中央の固体  ·  32 分割", "cube", {"steps": 32, "strength": Q(1, 4096)}),
        ],
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument(
        "--study", action="store_true", help="replay all published cases"
    )
    parser.add_argument(
        "--mesh", type=Path, help="JSON array of [phase, four rational vertices]"
    )
    parser.add_argument("--steps", type=int)
    for flag in ("strength", "wind", "end", "radius"):
        parser.add_argument("--" + flag, type=Q)
    args = parser.parse_args()
    params = {
        k: v
        for k, v in vars(args).items()
        if k not in ("mesh", "study", "out") and v is not None
    }
    if args.study and (params or args.mesh):
        parser.error("use --study alone with --out")
    if args.study:
        record = examples()
    else:
        cells = (
            parse_mesh(json.loads(args.mesh.read_text())) if args.mesh else cube_cells()
        )
        record = study({"body": cells}, [("指定条件", "body", params)])
    from .material_view import render

    html = render(record)
    args.out.mkdir(exist_ok=True, parents=True)
    (args.out / "affine.json").write_text(encode(record))
    (args.out / "affine.html").write_text(html)


if __name__ == "__main__":
    main()
