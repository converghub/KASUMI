"""Transparent input for Kasumi.Grid.Integer.Sparse.Archive.solve.

The saved witness is linear in the number of stored face velocities,
sparse entries and incident rays. No approximate reference solution,
dense operator or time-polynomial array needs to be stored.
"""

from itertools import chain

import numpy as np

from .coupled_bounds import BITS
from .coupled_grid import GAS

NAME = "coupled-grid.txt"
MAGIC = "KASUMI-GRID 4"


def encode(q):
    return f"{q.numerator}/{q.denominator}"


def quantities(r, limits, energy):
    return [
        *r["values"],
        *r["bars"],
        r["total"],
        r["total_bar"],
        r["stopped"],
        abs(r["total"] - r["stopped"]) + r["total_bar"],
        *r["budgets"],
        *r["chosen"],
        *r["midpoint"],
        r["sampled"],
        r["selected"],
        r["selected_rounding"],
        limits["velocity"],
        limits["displacement"],
        limits["corrected_velocity"],
        limits["corrected_displacement"],
        limits["midpoint_velocity"],
        limits["midpoint_displacement"],
        energy,
        r["load_work"],
    ]


def _ints(values):
    return " ".join(str(int(x)) for x in values)


def lines(g, a, v0, result, history, site):
    yield MAGIC
    gas = np.flatnonzero(g.material.ravel() == GAS)
    rec = result["records"].fine
    yield _ints(
        (
            g.n,
            g.tick // 2,
            len(v0),
            len(g.k),
            len(gas),
            rec.order,
            rec.amp,
            BITS,
            a.four,
        )
    )
    yield _ints(g.mass2)
    for i in range(len(g.k)):
        start, end = g.B.indptr[i : i + 2]
        items = zip(g.B.indices[start:end], g.B.data[start:end], strict=True)
        yield _ints(chain((g.k[i], g.r[i], g.kind[i]), chain.from_iterable(items)))
    for j in gas:
        z, y, _ = np.unravel_index(j, g.material.shape)
        yield _ints(
            chain(
                [j],
                (
                    r[beam, z, y]
                    for beam in range(5)
                    for r in (a.origin, a.speed, a.strength)
                ),
            )
        )
    yield _ints(v0)
    for w in result["mid"]:
        yield _ints(w)
    if site is None:
        yield "0"
    else:
        yield _ints((1, *site.indices))
        yield " ".join(encode(q) for q in site.observations)
        yield _ints(site.d)
        yield _ints(site.v)
    if len(history) != g.tick // 2 + 1:
        raise ValueError("格子記録の時刻数が一致しません。")
    for row in history:
        yield " ".join(encode(q) for q in row)


def write(path, g, a, v0, result, history, site):
    with path.open("w", encoding="ascii", newline="\n") as f:
        for line in lines(g, a, v0, result, history, site):
            f.write(line + "\n")


def velocities(path, g):
    """Read only the unknowns, then replay and match the entire file."""
    n = g.tick // 2
    faces = g.mass2.size
    rows = len(g.k)
    gas = np.count_nonzero(g.material == GAS)
    w = np.empty((n, faces), dtype=np.int64)
    with path.open("r", encoding="ascii") as f:
        for _ in range(4 + rows + gas):
            if not f.readline():
                raise ValueError("格子記録が途中で切れています。")
        for i in range(n):
            line = f.readline()
            if len(line) > 22 * faces:
                raise ValueError("保存した面速度の行が長すぎます。")
            try:
                row = np.fromstring(line, dtype=np.int64, sep=" ")
            except (ValueError, OverflowError) as exc:
                raise ValueError("保存した面速度を読めません。") from exc
            if row.size != faces:
                raise ValueError("面速度の個数が一致しません。")
            w[i] = row
    return w


def verify(path, g, a, v0, result, history, site):
    with path.open("r", encoding="ascii", newline="") as f:
        for i, line in enumerate(lines(g, a, v0, result, history, site), 1):
            if f.readline() != line + "\n":
                raise ValueError(f"格子記録の {i} 行目が再計算と一致しません。")
        if f.read(1):
            raise ValueError("格子記録の末尾に余分なデータがあります。")
