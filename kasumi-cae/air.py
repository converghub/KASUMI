"""The saved flow at more points around a body, for smoke in the 3D view.

The saved samples are too far apart to follow air that passes close to a
body. Every value in the fluid is the solution itself: its quadratic elements
are evaluated at the new points. One layer of points inside the body continues
the elements at its wall, so that air followed between the points slides along
the wall as computed. That layer is marked, and never shown.
"""

from __future__ import annotations

import json
from itertools import product
from types import SimpleNamespace

import numpy as np
from scipy.ndimage import binary_dilation

from solvers.simplex import basis
from solvers.views import raster

# Samples across the body, and body widths of air kept on each side of it.
ACROSS = 26
BESIDE = 0.95
NEXT = [s for s in product((-1, 0, 1), repeat=3) if any(s)]
CUBE = np.ones((3, 3, 3), dtype=bool)


def around(folder):
    """Axes in metres, three velocities (x fastest) and a mark for the fluid."""
    p = json.loads((folder / "case.json").read_text(encoding="utf-8"))["parameters"]
    with np.load(folder / "skin.npz", allow_pickle=False) as data:
        low, high = data["xyz"].min(axis=0), data["xyz"].max(axis=0)
    with np.load(folder / "projection.npz", allow_pickle=False) as data:
        nodes, points, velocity = (data[k] for k in ("nodes", "points", "velocity"))
    h = p["height"]
    room = np.array([p["length"], h, p["width"]]) / h
    low, high = low / h, high / h
    size = float((high - low)[1:].max())
    a = np.maximum(0, low - BESIDE * size)
    b = np.minimum(room, high + BESIDE * size)
    a[0], b[0] = 0, room[0]
    g = SimpleNamespace(d=3, coords=points[nodes] - a)
    axes, owner, weights = raster(g, b - a, 1 + round(ACROSS / size))
    shape = tuple(len(x) for x in reversed(axes))
    fluid = owner >= 0
    out = np.zeros((3, len(owner)))
    inside = np.flatnonzero(fluid)
    for part in np.array_split(inside, max(1, len(inside) // 40000)):
        phi = basis(weights[part])[0]
        out[:, part] = np.einsum("ki,kia->ak", phi, velocity[nodes[owner[part]]])
    beyond(g.coords, velocity[nodes], owner, weights, axes, out)
    return [(x + s) * h for x, s in zip(axes, a)], out * p["speed"], fluid


def beyond(coords, velocity, owner, weights, axes, out):
    """Continue the flow into the body by one layer of points.

    A point takes the quadratic element of the nearest point in the fluid. On
    the wall that element is zero, so the values change sign there.
    """
    shape = np.array([len(x) for x in reversed(axes)])
    step = np.array([x[1] - x[0] for x in axes])
    known = (owner >= 0).reshape(shape)
    new = np.flatnonzero(binary_dilation(known, CUBE) & ~known)
    at = np.array(np.unravel_index(new, shape))
    source = np.full(len(new), -1)
    # Nearest neighbours last: they win.
    for shift in sorted(NEXT, key=lambda s: -np.sum((np.array(s[::-1]) * step) ** 2)):
        near = at + np.array(shift)[:, None]
        ok = np.all((near >= 0) & (near < shape[:, None]), axis=0)
        flat = np.ravel_multi_index(near * ok, shape)
        source = np.where(ok & (owner[flat] >= 0), flat, source)
    cells, lam = owner[source], weights[source]
    point = np.stack([axes[k][at[2 - k]] for k in range(3)], axis=1)
    for _ in range(6):
        phi, df = basis(lam)
        miss = point - np.einsum("ki,kia->ka", phi, coords[cells])
        J = coords[cells].transpose(0, 2, 1) @ df
        move = np.linalg.solve(J, miss[:, :, None])[:, :, 0]
        # Far outside a curved element its map may fold. Stay near it.
        move *= np.minimum(1, 0.7 / np.maximum(1e-12, abs(move).max(axis=1)))[:, None]
        lam = lam + np.column_stack((-move.sum(axis=1), move))
    good = (abs(miss).max(axis=1) < 1e-7) & (abs(lam).max(axis=1) < 3)
    out[:, new] = np.einsum("ki,kia->ak", basis(lam)[0], velocity[cells]) * good
