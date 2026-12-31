"""Energy-conjugate face motions on a three-dimensional reference grid.

The only unknowns on rigid tank walls are zero.  A face shared by two
materials carries a single normal motion.  Each row evaluates a volumetric,
shear or interface strain on face displacements.  Changing its sign has no
effect on its elastic or dissipative work.  All coefficients used by the
numerical solve have integer numerators and the same denominators as the
independent residual calculation.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations

import numpy as np
from scipy import ndimage, sparse

GAS, WATER, SOLID = 1, 2, 3
DRAG, FLUID, INTERNAL, SLIP = range(4)
K_SCALE = 16
VEL = 1 << 32
# Include the same closed surface band for analytic shapes and CAD.
BOUNDARY_TOL = 1e-8


def _body(p, points):
    """Sample the closed shape at reference cell centers."""
    o = np.array([p["cx"], p["cy"], p["cz"]])
    x = points - o
    size = p["size"]
    if p["shape"] == "sphere":
        return np.sum(x * x, axis=-1) <= (size / 2 + BOUNDARY_TOL) ** 2
    alpha, beta = np.deg2rad([p["angle"], p["pitch"]])
    c, s = np.cos(alpha), np.sin(alpha)
    a, b = np.cos(beta), np.sin(beta)
    rot = np.array([[c * a, -s, -c * b], [s * a, c, -s * b], [b, 0, a]])
    local = x @ rot
    if p["shape"] == "cuboid":
        half = np.array([size, p["thickness"], p["span"]]) / 2
        bound = abs(rot) @ half
        if np.any(o - bound <= 0) or np.any(o + bound >= [2, 1, 1]):
            raise ValueError("回転後の直方体が水槽の壁に触れます。")
        excess = np.maximum(abs(local) - half, 0)
        return np.linalg.norm(excess, axis=-1) <= BOUNDARY_TOL

    from netgen import occ

    from .geometry import file_body, solid_bounds

    body = file_body(p.get("_geometry"), size)
    for angle, axis in ((-p["pitch"], (0, 1, 0)), (p["angle"], (0, 0, 1))):
        if angle:
            body = body.Rotate(occ.Axis(occ.Pnt(0, 0, 0), occ.Vec(*axis)), angle)
    lo, hi = solid_bounds(body)
    if np.any(lo + o <= 0) or np.any(hi + o >= [2, 1, 1]):
        raise ValueError("回転後の立体が水槽の壁に触れます。")
    mask = np.all((x >= lo - BOUNDARY_TOL) & (x <= hi + BOUNDARY_TOL), axis=-1)
    for idx in zip(*np.nonzero(mask), strict=True):
        d = body.Distance(occ.Vertex(occ.Pnt(*x[idx])))
        if not np.isfinite(d) or d < 0:
            raise ValueError("物体と格子点の距離が求まりません。")
        mask[idx] = d <= BOUNDARY_TOL
    return mask


def geometry(p):
    n = p["grid"]
    z, y, x = (np.indices((n, n, 2 * n)) + 0.5) / n
    obj = _body(p, np.stack([x, y, z], axis=-1))
    if obj.sum() < 4 or any(np.ptp(idx) == 0 for idx in np.nonzero(obj)):
        raise ValueError(
            "物体の厚みが格子で表せません。大きくするか格子を細かくしてください。"
        )
    if any(np.take(obj, [0, -1], axis=i).any() for i in range(3)):
        raise ValueError("物体の外側に1セル以上の空間を確保してください。")
    if ndimage.label(obj)[1] != 1:
        raise ValueError("格子上で物体が分裂しています。形状か分割を変更してください。")
    level = int(np.floor(p["fill"] * n + 0.5))
    return np.where(obj, SOLID, np.where(y < level / n, WATER, GAS)).astype(np.int8)


@dataclass
class Grid:
    n: int
    tick: int
    material: np.ndarray
    mass2: np.ndarray
    ids: np.ndarray
    left: np.ndarray
    right: np.ndarray
    axis: np.ndarray
    B: sparse.csr_matrix
    k: np.ndarray
    r: np.ndarray
    kind: np.ndarray
    share: sparse.csr_matrix
    surface: np.ndarray
    solids: np.ndarray

    @property
    def volume(self):
        return Q(1, self.n**3)

    @property
    def Rscale(self):
        return 2 * self.tick * K_SCALE

    @property
    def mass(self):
        return self.mass2 * 0.5

    @property
    def cells(self):
        return self.material.size

    @property
    def div(self):
        return self.B[: self.cells]

    def centered(self, u):
        padded = np.append(u, u.dtype.type(0))
        pairs = padded[self.ids]
        return 0.5 * (pairs[:, 0] + pairs[:, 1])

    def force(self, pressure):
        return self.n * (self.div.T @ pressure.ravel())

    def distribute(self, v):
        return np.asarray(self.share @ v).reshape(self.material.shape)


class _Rows:
    def __init__(self, cells, faces, tick):
        self.cells = cells
        self.faces = faces
        self.rscale = 2 * tick * K_SCALE
        self.blocks = []
        self.count = 0

    def add(self, cols, signs, owners, spring, damping, kind):
        rows = np.arange(self.count, self.count + len(owners[0]))
        if not rows.size:
            return
        self.count += rows.size
        i = np.tile(rows, len(cols))
        j = np.concatenate(cols)
        v = np.repeat(np.array(signs, dtype=np.int64), rows.size)
        live = j >= 0

        def expand(value, scale):
            a = np.broadcast_to(value, rows.shape)
            return np.rint(a * scale).astype(np.int64)

        self.blocks.append(
            (
                i[live],
                j[live],
                v[live],
                np.concatenate(owners),
                np.tile(rows, len(owners)),
                np.full(len(owners) * rows.size, 1.0 / len(owners)),
                expand(spring, K_SCALE),
                expand(damping, self.rscale),
                expand(kind, 1),
            )
        )

    def collect(self):
        arrays = tuple(
            np.concatenate(group) for group in zip(*self.blocks, strict=True)
        )
        i, j, v, r, c, w, *coefficients = arrays
        B = sparse.csr_matrix((v, (i, j)), shape=(self.count, self.faces))
        share = sparse.csr_matrix((w, (r, c)), shape=(self.cells, self.count))
        B.sort_indices()
        return B, share, *coefficients


def _faces(index):
    for a in range(3):
        lower = [slice(None)] * 3
        lower[2 - a] = slice(None, -1)
        upper = lower.copy()
        upper[2 - a] = slice(1, None)
        yield index[tuple(lower)].ravel(), index[tuple(upper)].ravel()


def _connections(mat):
    ids = np.full((3, 2, mat.size), -1, dtype=np.int64)
    axes, left, right = [], [], []
    index = np.arange(mat.size).reshape(mat.shape)
    start = 0
    for a, (i, j) in enumerate(_faces(index)):
        ids[a, 1, i] = ids[a, 0, j] = np.arange(start, start + i.size)
        axes.append(np.full_like(i, a))
        left.append(i)
        right.append(j)
        start += i.size
    return ids, np.concatenate(left), np.concatenate(right), np.concatenate(axes)


def build(p, material=None):
    """Build the exact incidence matrices. Stored motion scales by 2^32."""
    mat = geometry(p) if material is None else material
    n, tick = p["grid"], 2 * p["steps"]
    if (
        mat.shape != (n, n, 2 * n)
        or mat.dtype != np.int8
        or not np.isin(mat, [GAS, WATER, SOLID]).all()
    ):
        raise ValueError("3相格子の寸法または相番号を確認してください。")
    ids, left, right, axis = _connections(mat)
    m = mat.ravel()
    rho = np.array([0, 1, 4, p["density"]], dtype=np.int64)[m]
    mass2 = rho[left] + rho[right]
    rows = _Rows(m.size, mass2.size, tick)
    index = np.arange(m.size).reshape(mat.shape)
    all_cells = index.ravel()
    solids = m == SOLID
    lam = np.array([0, 1, 36, 48])[m]
    mu = np.where(solids, p["modulus"], 0)
    eta = np.array([0, 1 / 512, 1 / 128, 1 / 32])[m]
    phase = np.where(solids, INTERNAL, FLUID)
    # The first block is the unscaled divergence. It also distributes
    # the incident pressure by the transpose, with the same incidence.
    rows.add(ids.reshape(6, -1), [-1, 1] * 3, [all_cells], lam * n * n, 0, phase)
    for a in range(3):
        rows.add(ids[a], [-1, 1], [all_cells], 2 * mu * n * n, 2 * eta * n * n, phase)

    # Symmetric off-diagonal strains have their natural location at
    # edges. A mixed edge cannot impose a fictitious no-slip condition.
    for a, b in combinations(range(3), 2):
        sl = [slice(None)] * 3
        sl[2 - a] = sl[2 - b] = slice(None, -1)
        i = index[tuple(sl)].ravel()
        j = i + index.strides[2 - a] // index.itemsize
        k = i + index.strides[2 - b] // index.itemsize
        l = k + j - i
        keep = (m[i] == m[j]) & (m[i] == m[k]) & (m[i] == m[l])
        i, j, k, l = (u[keep] for u in (i, j, k, l))
        rows.add(
            [ids[a, 1, i], ids[a, 1, k], ids[b, 1, i], ids[b, 1, j]],
            [-1, 1, -1, 1],
            [i, j, k, l],
            mu[i] * n * n,
            eta[i] * n * n,
            phase[i],
        )

    # Tangential pairs at unlike faces. An unscaled row is twice the
    # relative tangential speed, hence the quarter in the surface weight.
    for a in range(3):
        cut = (axis == a) & (m[left] != m[right])
        i, j = left[cut], right[cut]
        body = solids[i] | solids[j]
        kind = np.where(body, SLIP, DRAG)
        coefficient = np.where(body, p["slip"], p["drag"]) * n / 4
        for b in range(3):
            if b != a:
                rows.add(
                    [ids[b, 0, i], ids[b, 1, i], ids[b, 0, j], ids[b, 1, j]],
                    [-1, -1, 1, 1],
                    [i, j],
                    0,
                    coefficient,
                    kind,
                )

    # Potential energy of the moving free surface in gravity.
    surface = np.flatnonzero((axis == 1) & (m[left] == WATER) & (m[right] == GAS))
    rows.add([surface], [1], [left[surface], right[surface]], 1.5 * n, 0, DRAG)
    B, share, stiff, damp, kind = rows.collect()
    return Grid(
        n,
        tick,
        mat,
        mass2,
        ids,
        left,
        right,
        axis,
        B,
        stiff,
        damp,
        kind,
        share,
        surface,
        solids,
    )
