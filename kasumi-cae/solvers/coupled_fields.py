"""Reference cells, face-error envelopes and display geometry.

The solver lives on faces. The visualizations average velocities at cells
and displacements at vertices. They never feed back into any enclosure.
"""

from fractions import Fraction as Q

import numpy as np

from .coupled_bounds import outward, root
from .coupled_grid import GAS, K_SCALE, VEL

CHANNELS = [
    ["heat_shock", "衝撃波"],
    ["heat_drag", "気液抵抗"],
    ["heat_fluid", "流体粘性"],
    ["heat_solid", "固体粘性"],
    ["heat_slip", "固体界面すべり"],
    ["error_space", "面積積分差"],
    ["error_time", "時間離散化差"],
    ["error_iteration", "反復停止差"],
]

FIELDS = [
    ["overview", "三相の運動", ""],
    ["pressure", "入射圧 − λ × 体積ひずみ", ""],
    ["incident", "入射圧力", ""],
    ["vorticity", "渦度の大きさ", ""],
    ["strain", "固体の垂直ひずみノルム", ""],
    ["dilatation", "体積ひずみ", ""],
    ["displacement", "変位の大きさ", ""],
    ["velocity_bound", "法線速度の誤差上限（周囲6面）", ""],
    ["displacement_bound", "法線変位の誤差上限（周囲6面）", ""],
    *[
        [key, label + ("の累積熱量" if i < 5 else "（累積）"), ""]
        for i, (key, label) in enumerate(CHANNELS)
    ],
    ["material", "気体 1・水 2・固体 3", ""],
    *[["u" + key, "速度 " + key, ""] for key in "xyz"],
]


def vertices(g, d):
    """Interpolate a component only transversely to its face normal."""
    result = []
    padded = np.append(d, 0.0)
    for a in range(3):
        normal = 2 - a
        lo, hi = (padded[idx].reshape(g.material.shape) for idx in g.ids[a])
        x = np.concatenate([lo, hi.take([-1], axis=normal)], axis=normal)
        for j in range(3):
            if j == normal:
                continue
            padding = [(0, 0)] * 3
            padding[j] = (1, 1)
            u = np.pad(x, padding, mode="edge")
            x = 0.5 * (
                u.take(range(x.shape[j] + 1), axis=j)
                + u.take(range(1, x.shape[j] + 2), axis=j)
            )
        result.append(x)
    return result


def _gradient(g, v, axis):
    """Use centered or one-sided differences within each material."""
    q = 2 - axis
    mask = g.material
    y = v.reshape(mask.shape)
    live = np.roll(mask, -1, axis=q) == mask
    live.swapaxes(0, q)[-1] = False
    back = np.roll(live, 1, axis=q)
    f = np.where(live, np.roll(y, -1, axis=q) - y, 0.0)
    b = np.where(back, y - np.roll(y, 1, axis=q), 0.0)
    return g.n * (f + b) * np.where(live & back, 0.5, 1.0)


def curl(g, v):
    out = []
    for i, j in [(1, 2), (2, 0), (0, 1)]:
        out.append(_gradient(g, v[j], i) - _gradient(g, v[i], j))
    return np.sqrt(np.sum(np.square(out), axis=0))


def strain(g, d):
    # B order is fixed by coupled_grid.build.
    diag = (g.B[g.cells : 4 * g.cells] @ d).reshape((3, g.cells))
    volume = g.n * (g.div @ d)
    normal = g.n * np.linalg.norm(diag, axis=0)
    return volume, np.where(g.solids, normal, 0.0)


def _upper_positions(correction, scale, uniform):
    """Outward upper bounds on absolute corrections, in binary64."""
    magnitudes = np.abs(correction)
    x = magnitudes.astype(float)
    # A full ulp covers conversion even above 2^53.
    x = np.where(magnitudes > 2**53, np.nextafter(x, np.inf), x)
    x = x / scale
    x = np.where(magnitudes == 0, 0.0, np.nextafter(x, np.inf))
    u = x + outward(uniform)
    return np.where(u == 0, 0.0, np.nextafter(u, np.inf))


def cell_envelope(g, correction, scale, uniform):
    supported = _upper_positions(correction, scale, uniform)
    return np.append(supported, 0.0)[g.ids].max(axis=(0, 1))


def bounds(g, i, rec):
    """The public solution is the raw stopped mesh history.

    Distance to the target uses the *measured* correction plus the
    residual estimate about that correction. For all faces we can use
    the same reciprocal square root of the minimum mass.
    """
    fac = root(Q(2 * g.n**3, int(g.mass2.min())))
    amp = rec.fine.amp
    b = rec.fine.budget * fac
    t = Q(i, g.tick)
    dv = Q(int(np.abs(rec.fine.v).max()), VEL * amp)
    dd = Q(int(np.abs(rec.fine.d).max()), g.tick * VEL * amp)
    return {
        "velocity": dv + b,
        "displacement": dd + t * b,
        "corrected_velocity": b,
        "corrected_displacement": t * b,
        "midpoint_velocity": rec.iteration * fac,
        "midpoint_displacement": t * rec.iteration * fac,
    }


def sample(g, a, i, d, v, rec, shock, env):
    """One frame with the actual stopped fields in the reference tank."""
    x = d.astype(float) / (g.tick * VEL)
    u = g.centered(v.astype(float) / VEL)
    centered = g.centered(x)
    eps, solid = strain(g, x)
    front = a.front(i)
    first = front[1:].mean(axis=0) if a.four else front[0]
    incident = a.pressure(i)[1].ravel() / VEL
    lam = g.k[: g.cells] / (K_SCALE * g.n**2)
    vscale = rec.fine.amp * VEL
    f = {
        "material": g.material,
        "front": first / a.scale,
        "overview": np.linalg.norm(u, axis=0),
        "vorticity": curl(g, u),
        "strain": solid,
        "dilatation": eps,
        "pressure": incident - lam * eps,
        "incident": incident,
        "displacement": np.linalg.norm(centered, axis=0),
        "velocity_bound": cell_envelope(
            g, rec.fine.v, vscale, env["corrected_velocity"]
        ),
        "displacement_bound": cell_envelope(
            g, rec.fine.d, g.tick * vscale, env["corrected_displacement"]
        ),
    }
    for (key, _), values in zip(CHANNELS, rec.distribution(shock), strict=True):
        f[key] = values
    for key, data in zip("xyz", u, strict=True):
        f["u" + key] = data
    for key, _, _ in FIELDS:
        f[key] = f[key].reshape(g.material.shape)
        if not np.isfinite(f[key]).all():
            raise ArithmeticError("非有限の表示値があります。")
    for key, delta in zip("xyz", vertices(g, x), strict=True):
        f["d" + key] = delta
        f[key] = (np.arange(2 * g.n if key == "x" else g.n) + 0.5) / g.n
    return f


def diagnostics(g, a, i, d, v):
    """Use the solved fields for motion, pressure, strain and circulation."""
    x = d.astype(float) / (g.tick * VEL)
    eps, solid = strain(g, x)
    omega = curl(g, g.centered(v.astype(float) / VEL))
    surface = np.abs(x[g.surface]).max(initial=0.0)
    # A gas cell sharing one normal face with the moving solid.
    gas = g.material.ravel() == GAS
    pair = (gas[g.left] & g.solids[g.right]) | (gas[g.right] & g.solids[g.left])
    near = np.where(gas[g.left[pair]], g.left[pair], g.right[pair])
    pressure = a.pressure(i)[1].ravel()
    return {
        "surface": float(surface),
        "strain": float(solid.max(initial=0.0)),
        "compression": float(abs(eps[~g.solids]).max(initial=0.0)),
        "curl": float(omega.ravel()[gas].max(initial=0.0)),
        "contacts": int(np.count_nonzero(pressure[near])),
    }
