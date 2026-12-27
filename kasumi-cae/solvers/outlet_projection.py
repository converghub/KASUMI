"""Transfer inward outlet flux bounds to the exact frozen P2 projection.

Run as python -m solvers.outlet_projection <saved run>. There is no linear
solve here. The pressure vector is a trial potential, even if inaccurate.
See WP 20, sections 7 and 8. Rates are dimensionless, before normalization.
"""

import argparse
import json
from fractions import Fraction
from math import factorial, isqrt
from pathlib import Path
from types import SimpleNamespace

import numpy as np

from . import outlet
from .certify import Graph


def profiles(data, graph):
    """Recover *all* mobile exterior faces with their outward orientation."""
    ids = np.flatnonzero(data["free"])
    active = [i for i, r in enumerate(graph.R) if r == graph.n]
    if not active:
        raise ValueError("No outlet connected to the pressure graph")
    face = data["face"].astype(np.intp, copy=False)
    owner = np.empty(len(data["free"]), dtype=np.intp)
    local = np.empty_like(owner)
    rows, sides = np.nonzero(data["sign"] == 1)
    owner[face[rows, sides]], local[face[rows, sides]] = rows, sides
    exposed = np.zeros(len(owner), dtype=bool)
    exposed[ids[active]] = True
    flow = SimpleNamespace(
        faces=SimpleNamespace(outlet=exposed, owner=owner, local=local),
        g=SimpleNamespace(d=graph.d, points=data["points"], nodes=data["nodes"]),
        u=data["velocity"],
        change=data["lift"],
    )
    nets, den = outlet._trace(flow)
    # Integrating the entire net must give the graph input plus the actual
    # RT change. Check every face independently, not just the outlet sum.
    for k, net in zip(active, nets, strict=True):
        if sum(net) * graph.F != graph.v[k] * den * len(net) * factorial(graph.d - 1):
            raise ValueError("The outlet trace disagrees with the P2 face moment")
    return active, nets, den


def root_upper(x):
    """For x = a/b >= 0 use ceil(sqrt(a*b))/b with an integer comparison."""
    if x < 0:
        raise ArithmeticError("Negative squared bound")
    a, b = x.as_integer_ratio()
    n = isqrt(a * b)
    return Fraction(n + (n * n < a * b), b)


def transfer(graph, active):
    """Exact shift and outward radius from one feasible flow and one potential."""
    q, r = graph.residual(graph.p)
    h = graph.route(r)
    # h routes Bq-b, hence S=q-h is feasible. The pressure trial q is
    # orthogonal to S-P in the correction metric after subtracting P.
    s = [a - b for a, b in zip(q, h, strict=True)]
    if graph.B(s) != graph.b:
        raise ArithmeticError("Unbalanced flow witness")
    gap_squared = Fraction(graph.bil(h, h)[1], graph.S)
    weight_sum = Fraction(sum(graph.w[i] for i in active), graph.wden)
    shared = root_upper(weight_sum * gap_squared)
    shift = Fraction(sum(s[i] - graph.v[i] for i in active), 2 * graph.F)
    spread = Fraction(sum(abs(s[i] + q[i] - 2 * graph.v[i]) for i in active), graph.F)
    return shift, (spread + shared) / 4, gap_squared, weight_sum


def certificate(data):
    graph = Graph(data, moments=True)
    active, nets, scale = profiles(data, graph)
    left, right, den = outlet._enclose(graph.d, nets, scale)
    lo, hi = Fraction(left, den), Fraction(right, den)
    shift, radius, energy, weights = transfer(graph, active)
    low = max(Fraction(0), lo - shift - radius)
    high = hi - shift + radius
    if high < low:
        raise ArithmeticError("Empty projected outlet enclosure")
    return {
        "installed": (lo, hi),
        "projected": (low, high),
        "shift": shift,
        "radius": radius,
        "gap_squared_upper": energy,
        "outlet_weight_sum": weights,
        "outlet_faces": len(active),
        "dimension": graph.d,
    }


def read(folder):
    with np.load(Path(folder) / "projection.npz", allow_pickle=False) as arrays:
        return certificate(dict(arrays))


def report(result):
    output = {}
    for name in ("installed", "projected"):
        lo, hi = result[name]
        output[name] = {
            "exact": [str(lo), str(hi)],
            "outward": [
                outlet._outward(*lo.as_integer_ratio(), -1),
                outlet._outward(*hi.as_integer_ratio(), 1),
            ],
        }
    for key, item in result.items():
        if key not in output:
            output[key] = str(item) if isinstance(item, Fraction) else item
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="Directory containing projection.npz")
    args = parser.parse_args()
    try:
        print(json.dumps(report(read(args.folder)), indent=2, allow_nan=False))
    except (ValueError, KeyError, OSError, ArithmeticError) as exc:
        parser.error(str(exc))
