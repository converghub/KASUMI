"""Accumulate the exact integral of four quadratic losses on one step."""

from ctypes import CDLL, c_int, c_size_t
from functools import cache
from math import lcm
from pathlib import Path

import numpy as np


@cache
def _accelerator():
    path = Path(__file__).resolve().parents[1] / "build" / "grid-moments.dylib"
    if not path.is_file():
        return None
    try:
        op = CDLL(str(path)).grid_moments
    except (OSError, AttributeError):
        return None
    ptr = np.ctypeslib.ndpointer
    op.restype = c_int
    op.argtypes = [
        c_size_t,
        c_size_t,
        ptr(dtype=np.int64, ndim=2, flags=("C_CONTIGUOUS", "ALIGNED")),
        ptr(dtype=np.int64, ndim=1, flags=("C_CONTIGUOUS", "ALIGNED")),
        ptr(dtype=np.int64, ndim=1, flags=("C_CONTIGUOUS", "ALIGNED")),
        ptr(dtype=np.uint64, ndim=3, flags=("C_CONTIGUOUS", "ALIGNED", "WRITEABLE")),
    ]
    return op


@cache
def denominator(order):
    return lcm(*range(1, 2 * order))


@cache
def weights(order):
    den = denominator(order)
    return tuple(
        (i, j, (2 if i != j else 1) * (den // (i + j + 1)))
        for i in range(order)
        for j in range(i, order)
    )


def _portable(z, r, kind):
    """Return the numerator in units of 1/lcm(1,...,2*order-1)."""
    out = []
    for k in range(4):
        ix = np.flatnonzero((kind == k) & (r > 0))
        if not ix.size:
            out.append(0)
            continue
        x = np.ascontiguousarray(z[:, ix], dtype=object)
        y = x * r[ix]
        out.append(sum(w * np.dot(x[i], y[j]) for i, j, w in weights(len(z))))
    return out


def moments(z, r, kind):
    order, rows = z.shape
    if r.shape != (rows,) or kind.shape != r.shape or order == 0:
        raise ValueError("散逸の行数が格子と一致しません。")
    op = _accelerator()
    if op is None:
        return _portable(z, r, kind)
    pairs = weights(order)
    buf = np.empty((len(pairs), 4, 2), dtype=np.uint64)
    if not op(
        rows,
        order,
        np.ascontiguousarray(z),
        np.ascontiguousarray(r),
        np.ascontiguousarray(kind),
        buf,
    ):
        return _portable(z, r, kind)
    # v = (signed high word) * 2^64 + (unsigned low word).
    vals = buf[:, :, 0].astype(object) + (
        buf[:, :, 1].view(np.int64).astype(object) << 64
    )
    out = np.array([w for _, _, w in pairs], dtype=object) @ vals
    return out.tolist()
