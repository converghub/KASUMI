"""Staggered tank with moving inlet degrees of freedom and nonlinear shear."""

from dataclasses import dataclass
from fractions import Fraction as Q

import numpy as np
from scipy import sparse

from . import coupled_grid as cg
from .coupled_load import vortex

SCALE = 1 << 40
WARM = 1 << 32
CHANNELS = ("shock", "drag", "fluid", "solid", "slip")


@dataclass
class Stencil:
    grid: cg.Grid
    ports: np.ndarray
    B: sparse.csr_matrix
    share: sparse.csr_matrix
    mass2: np.ndarray
    k16: np.ndarray
    cubic: np.ndarray
    kind: np.ndarray
    area: np.ndarray
    wind: np.ndarray
    damping0: np.ndarray
    gain: int
    initial: np.ndarray

    @property
    def dscale(self):
        return 4 * WARM * self.grid.Rscale

    def damping(self, thermal):
        # Column weights in the original grid are 1, 1/2 or 1/4.
        if thermal.shape != (self.grid.cells,) or not np.isfinite(thermal).all():
            raise ValueError("invalid cell heating")
        if (thermal < 0).any() or np.max(thermal) * max(1, self.gain) > 4096:
            raise ArithmeticError("thermal scaling outside the integer guard")
        heat = np.rint(thermal * WARM).astype(np.int64)
        factors = 4 * WARM + self.gain * (self.share.T @ heat)
        if int(factors.max()) * int(self.damping0.max()) >= 2**63:
            raise ArithmeticError("viscosity overflow")
        return self.damping0 * factors

    def centered(self, a):
        result = self.grid.centered(a[: self.grid.mass2.size])
        result[0, self.ports] += a[self.grid.mass2.size :] / 2
        return result


def inlet_columns(g, ports):
    """Restore the right face in divergence, strain and tangential jump rows."""
    ids = np.arange(ports.size)
    rows, columns, values = (
        [ports, ports + g.cells],
        [ids, ids],
        [ids * 0 + 1, ids * 0 + 1],
    )
    # At the right edge a tangential jump has an inner x-face and a
    # previously fixed outer x-face. Restore exactly the same coefficient.
    # Geometry cannot depend on a small drag rounding to zero. Only
    # the gravity rows carry a positive spring in this channel.
    boundary = np.asarray(g.share[ports].sum(axis=0)).ravel() > 0
    mixed = np.flatnonzero(
        boundary & ((g.kind == cg.DRAG) | (g.kind == cg.SLIP)) & (g.k == 0)
    )
    candidates = g.ids[0, 0, ports]
    part = g.B[mixed][:, candidates].tocoo()
    rows.append(mixed[part.row])
    columns.append(part.col)
    values.append(part.data)
    return sparse.csr_matrix(
        (np.concatenate(values), (np.concatenate(rows), np.concatenate(columns))),
        shape=(g.B.shape[0], ports.size),
        dtype=np.int64,
    )


def assemble(p, *, gain=8, material=None):
    """Open the gas part of the right wall. Positive incident speed points left."""
    if type(gain) is not int or not 0 <= gain <= 1024:
        raise ValueError("gain must be an integer between 0 and 1024")
    if not 1 <= p["shock_mach"] <= 1000:
        raise ValueError("compression requires a nominal shock Mach number >= 1")
    for key, low, high in (
        ("grid", 4, 48),
        ("steps", 1, 4096),
        ("density", 1, 4096),
        ("iterations", 1, 4096),
    ):
        if type(p[key]) is not int or not low <= p[key] <= high:
            raise ValueError(f"invalid {key}")
    for key in ("swirl", "modulus", "drag", "slip"):
        if (
            not (-128 if key == "swirl" else 0)
            <= p[key]
            <= (128 if key == "swirl" else 4096)
        ):
            raise ValueError(f"invalid {key}")
    g = cg.build(p, material)
    if not g.surface.size or not g.solids.any():
        raise ValueError("a free surface and solid cells are required")
    ends = np.arange(g.cells).reshape(g.material.shape)[:, :, -1]
    ports = ends[g.material[:, :, -1] == cg.GAS]
    if not ports.size:
        raise ValueError("the right wall has no gas inlet")
    # The grid uses Cartesian velocities. The oriented port row measures -vx.
    npin = ports.size
    eye = sparse.eye(npin, dtype=np.int64, format="csr")
    B = sparse.bmat([[g.B, inlet_columns(g, ports)], [None, -eye]], format="csr")
    B.sum_duplicates()
    B.sort_indices()
    share = sparse.hstack(
        [
            4 * g.share,
            sparse.csr_matrix(
                (np.full(npin, 4), (ports, np.arange(npin))), shape=(g.cells, npin)
            ),
        ],
        format="csr",
    ).astype(np.int64)
    if np.any(share.data < 0) or np.any(share.sum(axis=0) != 4):
        raise ArithmeticError("heat shares do not form a partition")
    initial = vortex(g, p) * (SCALE // cg.VEL)
    zeros = np.zeros(npin, dtype=np.int64)
    mass2 = np.concatenate([g.mass2, zeros + 1])
    k16 = np.concatenate([g.k, zeros])
    damping0 = np.concatenate([g.r, zeros])
    kind = np.concatenate([g.kind, zeros])
    if min(k16.min(), damping0.min()) < 0 or np.any(mass2 <= 0):
        raise ValueError("nonpositive mass or negative stiffness/damping")
    # Each solid edge uses μ/2 times the simple shear energy of the
    # continuum model, with s = n Bx. Normal rows retain their linear law.
    cubic = (kind == cg.INTERNAL) & (np.arange(k16.size) >= 4 * g.cells) & (k16 > 0)
    area = np.zeros_like(k16)
    area[-npin:] = g.n
    mach = Q(str(p["shock_mach"]))
    wind = np.zeros_like(area)
    wind[-npin:] = round(Q(2, 3) * (mach - 1 / mach) * SCALE)
    return Stencil(
        g,
        ports,
        B,
        share,
        mass2,
        k16,
        cubic,
        kind,
        area,
        wind,
        damping0,
        gain,
        np.concatenate([initial, zeros]),
    )
