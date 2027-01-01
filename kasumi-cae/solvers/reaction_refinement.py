"""Repeat the shear comparison from one recorded start at four time steps.

The interval is for the largest absolute difference of pressure jumps at
matching port faces. Each level advances one step, so the endpoint times
differ. A zero lower bound is inconclusive. Analytic shapes only (no CAD).
"""

import argparse
import json
from dataclasses import replace
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

import numpy as np

from .coupled_bounds import outward
from .reaction_cert import enclose
from .reaction_grid import SCALE, assemble
from .reaction_history import _json, _parameters, verify
from .reaction_pair import _same, assess
from .receiver import Stepper


def _push(r, upper):
    """Outward bound for r * (3*r + sqrt(9*r² + 16)) / 4 on compression."""
    if r <= 0:
        return Q(0)
    n, d = r.numerator << 80, r.denominator << 80
    disc = 9 * n**2 + 16 * d**2
    root = isqrt(disc)
    if upper and root**2 < disc:
        root += 1
    return Q(n * (3 * n + root), 4 * d**2)


def _peak(wind, w, w0, radii, scale=SCALE):
    """Nondecreasing load over the signed relative speed, including closure."""
    # assess rounds each norm radius up in both binary and decimal.
    e, e0 = map(Q, radii)
    lo = hi = Q(0)
    for u, vx, vx0 in zip(wind, w, w0, strict=True):
        x = Q(int(u), SCALE) + Q(int(vx), scale)
        y = Q(int(u), SCALE) + Q(int(vx0), scale)
        a, b = _push(x - e, False), _push(x + e, True)
        c, d = _push(y - e0, False), _push(y + e0, True)
        lo = max(lo, a - d, c - b)
        hi = max(hi, b - c, d - a)
    return [outward(lo, False), outward(hi)]


def _refined(base, p, factor):
    g = base.grid
    a = assemble(
        p | {"steps": p["steps"] * factor}, gain=base.gain, material=g.material
    )
    _same(g, a.grid, ("n", "material", "left", "right", "axis", "ids", "surface"))
    _same(
        base, a, ("ports", "mass2", "kind", "area", "wind", "k16", "cubic", "initial")
    )
    for key in ("B", "share"):
        _same(
            getattr(base, key), getattr(a, key), ("shape", "indptr", "indices", "data")
        )
    if a.grid.tick != g.tick * factor or a.dscale != base.dscale * factor:
        raise ValueError("incompatible time scale")
    # Damping shares a denominator with the step. Re-rounding the material
    # inputs could alter its physical value even with an unchanged grid.
    if int(base.damping0.max()) * factor >= 2**63:
        raise ArithmeticError("scaled damping outside integer range")
    a.damping0 = base.damping0 * factor
    a.grid.r = g.r * factor
    return a


def _polish(a, iterations, pos, v, dnum, w, scale):
    # Re-evaluate the residual of the integer trial, then use CG on
    # binary64 corrections in lattice units. Only the final integer
    # enclosure, independent of these proposed directions, is binding.
    method = Stepper(a, iterations)
    g = a.grid
    strain = (method.B @ pos) / (g.tick * SCALE)
    ratio = scale // SCALE
    x, u, mid, wind = (y.astype(object) * ratio for y in (pos, v, w, a.wind))
    for _ in range(3):
        cert = enclose(
            a.B,
            a.mass2,
            a.k16,
            a.cubic,
            dnum,
            a.dscale,
            a.area,
            wind,
            g.n,
            g.tick,
            scale,
            x,
            u,
            mid,
            wide=True,
            correction=True,
        )
        res = np.asarray(cert["residual_units"], dtype=float)
        if np.max(np.abs(res)) < 0.5:
            break
        tangent = method.evaluate(
            strain,
            v / SCALE,
            dnum / a.dscale,
            np.asarray(mid, dtype=float) / float(scale),
        )[1]
        delta, _ = method.direction(res, tangent, 0.01)
        mid += np.array([round(float(z)) for z in delta], dtype=object)
    return mid


def _without_edges(a):
    """Remove just the off-diagonal elastic rows, keeping normal stiffness."""
    k16 = a.k16.copy()
    k16[a.cubic] = 0
    g = replace(a.grid, k=k16[: a.grid.k.size].copy())
    return replace(a, grid=g, k16=k16, cubic=np.zeros_like(a.cubic))


def refinement(folder, *, bits=40, edges_only=False):
    """Replay all records before comparing two moduli at the same x, v and heat."""
    if type(bits) is not int or not 40 <= bits <= 96:
        raise ValueError("use 40 to 96 binary places")
    scale = 1 << bits
    ratio = scale // SCALE
    folder = Path(folder)
    checked = verify(folder)
    if "common_start" not in checked:
        raise ValueError("a shear comparison witness is required")
    doc = _json(folder / "summary.json")
    p = _parameters(doc, None)
    if p["shape"] not in ("sphere", "cuboid"):
        raise ValueError("refinement supports analytic shapes only")
    origin = checked["common_start"]
    with np.load(folder / "witness.npz", allow_pickle=False) as data:
        x, v, thermal = data["x"], data["v"], data["thermal"]
        coarse = (data["w"], data["w0"])
    elastic = assemble(p, gain=doc["gain"])
    p0 = p | {"modulus": 0}
    off = (
        None
        if edges_only
        else assemble(p0, gain=doc["gain"], material=elastic.grid.material)
    )
    levels = []
    for factor in (1, 2, 4, 8):
        a = elastic if factor == 1 else _refined(elastic, p, factor)
        if edges_only:
            b = _without_edges(a)
        else:
            b = off if factor == 1 else _refined(off, p0, factor)
        # The verified x is below 2^52 in magnitude, so scaling by at most
        # eight fits int64 and keeps x/(tick*SCALE) exactly unchanged.
        pos = x * factor
        dnum = a.damping(thermal)
        if factor == 1 and not edges_only:
            w, w0 = coarse
        else:
            method = Stepper(a, p["iterations"])
            strain = (method.B @ pos) / (a.grid.tick * SCALE)
            args = (strain, v / SCALE, dnum / a.dscale)
            w = method.solve(*args)[0]
            w0 = Stepper(b, p["iterations"]).solve(*args)[0]
        if ratio != 1:
            w, w0 = (
                _polish(model, p["iterations"], pos, v, dnum, mid, scale)
                for model, mid in ((a, w), (b, w0))
            )
            position, velocity = pos.astype(object) * ratio, v.astype(object) * ratio
        else:
            position, velocity = pos, v
        comparison = assess(
            a, b, position, velocity, dnum, w, w0, scale=scale, edges_only=edges_only
        )
        if (
            not edges_only
            and factor == 1
            and ratio == 1
            and comparison != origin["comparison"]
        ):
            raise ValueError("coarse comparison mismatch")
        ports = slice(-a.ports.size, None)
        levels.append(
            {
                "factor": factor,
                "tick": a.grid.tick,
                "h": 1 / a.grid.tick,
                "pressure_jump_max": _peak(
                    a.wind[ports],
                    w[ports],
                    w0[ports],
                    comparison["radius_upper"],
                    scale,
                ),
                "comparison": comparison,
            }
        )
    return {
        "step_index": origin["step_index"],
        "start_time": origin["step_index"] / elastic.grid.tick,
        "trajectory_sha256": checked["trajectory_sha256"],
        "levels": levels,
        "bits": bits,
        "removed": "off_diagonal_elasticity" if edges_only else "mu",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "folder", type=Path, help="verified receiver output with --compare"
    )
    parser.add_argument(
        "--bits",
        type=int,
        default=40,
        help="midpoint storage precision (40 to 96 binary places)",
    )
    parser.add_argument(
        "--edges-only", action="store_true", help="keep all normal stiffness terms"
    )
    args = parser.parse_args()
    print(
        json.dumps(
            refinement(args.folder, bits=args.bits, edges_only=args.edges_only),
            indent=2,
            allow_nan=False,
        )
    )


if __name__ == "__main__":
    main()
