"""Traces of the travelling solution. Display samples never enter a heat integral."""

import math
from fractions import Fraction

import numpy as np

from .arc_core import traces

FIELDS = [
    ["pressure", "圧力（軸方向圧縮応力）", ""],
    ["material", "気体 1・液体 2・固体 3", ""],
    ["temperature", "温度（成分＋）", ""],
    ["temp_minus", "温度（成分−）", ""],
    ["density", "密度（1成分）", ""],
    ["energy", "比内部エネルギー", ""],
    ["vorticity", "渦度 z（不連続面を除く）", ""],
    ["curl_x", "渦度 x（不連続面を除く）", ""],
    ["ux", "速度 x", ""],
    ["uy", "速度 y", ""],
    ["uz", "速度 z（成分＋）", ""],
    ["uz_minus", "速度 z（成分−）", ""],
    ["speed", "速さ（成分＋）", ""],
    ["drag", "抵抗発熱密度（1成分）", ""],
    ["viscous", "液体粘性発熱密度（1成分）", ""],
    ["solid", "固体粘性発熱密度（1成分）", ""],
    ["flux", "熱流束 y（成分＋）", ""],
    ["flux_minus", "熱流束 y（成分−）", ""],
    ["strain", "固体のせん断変形 F₃₂", ""],
    ["compression", "密度比 ρ₀/ρ", ""],
    ["stored", "固体の比弾性エネルギー", ""],
    ["shear", "せん断応力 yz（1成分）", ""],
    ["normal", "法線応力 zz（1成分）", ""],
]


def frames(p):
    """Include both limiting traces of the open time window."""
    return [[f"frame-{i:03d}.npz", p["duration"] * (i / 16)] for i in range(17)]


def _axes(p, center, scale, full):
    length, radius = p["length"], p["radius"]
    n = int(p["resolution"])
    n = n if full else max(8, n // 2)
    # The exact solution is constant along x on each side of the front.
    # Use adjacent binary64 locations for the two one-sided traces.
    x = np.array(
        [center - length, center, math.nextafter(center, math.inf), center + length]
    )
    half = max(4, n // 4)
    z = (np.arange(-half, half + 1) / (2 * half)) * radius
    height = -1 - np.sqrt(radius**2 - z**2)
    inset = np.array([-1.0, -0.5, 0, 0.5, 1.0]) / scale - 0.5
    # Resolve both traces of the circular interface at every stored z,
    # the two planar contacts, the vortex core, and its two extrema.
    y = np.unique(
        np.concatenate(
            [
                np.linspace(-2 - radius, -1, n + 1),
                np.linspace(-1, 2, 3 * n + 1),
                height,
                np.nextafter(height, math.inf),
                inset[(-1 <= inset) & (inset <= 0)],
                [math.nextafter(0, math.inf), math.nextafter(1, math.inf)],
            ]
        )
    )
    if not all(np.isfinite(a).all() and (np.diff(a) > 0).all() for a in (x, y, z)):
        raise ValueError("移動観測域の座標を倍精度で分離できません。")
    return x, y, z, height


def _mid(v):
    return float(v.mid)


def samples(p, t, full):
    """Pointwise Rail.body, Crossing.branch and Offset.branch including the left traces."""
    # Very small offsets mark the immediate right traces of planar contacts.
    # Products with these offsets may round to zero in the picture.
    with np.errstate(under="ignore", over="raise", divide="raise", invalid="raise"):
        return _samples(p, t, full)


def _samples(p, t, full):
    if not 0 <= t <= p["duration"]:
        raise ValueError("指定された時刻が移動観測域の範囲外です。")
    gas, material, jump = traces(p)
    g1, m1 = gas.post(jump), material.post(jump)
    n, omega, eps = p["shock_mach"], p["curl"], p["variation"]
    speed = float(Fraction(str(p["mach"])) - Fraction(str(n)))
    slope = omega / n
    scale = (1 + slope**2) / (2 * eps)
    center = speed * t
    x, ya, z, h = _axes(p, center, scale, full)
    y = ya[None, :, None]
    post = x > center
    lower = y <= h[:, None, None]
    layer, solid = y > 0, y > 1

    def side(u, v):
        return np.where(post, _mid(v), _mid(u))

    r_g, r_m = _mid(gas.r(jump)), _mid(material.r(jump))
    jg = np.where(post, 1 / r_g, 1)
    jm = np.where(post, 1 / r_m, 1)
    delta = y + 0.5
    c = (scale * delta) ** 2
    profile = 1 - slope * delta / (1 + c)
    axial = np.where(layer, _mid(material.speed(jump)) * jm, n * profile * jg)
    u = speed + axial
    # Retain a prescribed near-zero centre velocity when M-N rounds to -N.
    u = np.where((delta == 0) & ~post, p["mach"], u)
    gap = lower * (p["tension"] / p["radius"])
    pressure = side(gas.p, g1.p) - gap
    density = np.where(
        layer, side(material.rho, m1.rho), side(gas.rho, g1.rho) / profile**2
    )
    theta = side(gas.temp, g1.temp) * profile**2
    temp = side(material.temp, m1.temp)
    internal = side(material.energy / material.rho, m1.energy / m1.rho)
    alpha, nu, k = p["alpha"], p["nu"], p["stiffness"]
    drift = p["drift"] * math.exp(-t)
    slip = solid * p["slip"]
    rate = alpha * y * layer
    angle = solid * rate * t
    z_base = layer * alpha * (y**2 / 2 + nu * t) + slip
    up = z_base + layer * drift
    remaining = float(Fraction(str(nu)) - Fraction(str(k)) * Fraction(str(t)))
    viscosity = np.where(solid, remaining, nu)
    viscous = density * viscosity * rate**2
    drag = layer * density * drift**2

    def flux(sign):
        return (
            viscous * y / 3
            + (1 - sign * p["exchange"]) * drag * y
            + density * (nu * alpha * slip + solid * k * t * alpha**2 / 3)
        )

    columns = {
        "pressure": pressure,
        "material": np.where(solid, 3.0, np.where(lower | layer, 2.0, 1.0)),
        "temperature": np.where(layer, temp * (5 - y), theta),
        "temp_minus": np.where(layer, temp * (3 - y), theta),
        "density": density,
        "energy": np.where(layer, internal, theta + gap / density),
        "vorticity": np.where(layer, 0, omega * jg * (1 - c) / (1 + c) ** 2),
        "curl_x": rate,
        "ux": u,
        "uy": 0.0,
        "uz": up,
        "uz_minus": z_base - layer * drift,
        "speed": np.hypot(u, up),
        "drag": drag,
        "viscous": (~solid) * viscous,
        "solid": solid * viscous,
        "flux": flux(1),
        "flux_minus": flux(-1),
        "strain": angle,
        "compression": np.where(layer, jm, jg),
        "stored": k * angle**2 / 2,
        "shear": density * nu * rate,
        "normal": -pressure + 2 * density * k * angle**2,
    }
    fields = {"x": x, "y": ya, "z": z}
    for key, title, _ in FIELDS:
        if not np.isfinite(columns[key]).all():
            raise ValueError(f"{title}を倍精度の有限値で表示できません。")
        fields[key] = np.broadcast_to(columns[key], (len(z), len(ya), len(x)))
    return fields


def vtk(stream, fields):
    from .rectilinear import write_vtk

    write_vtk(
        stream,
        fields,
        FIELDS,
        "KASUMI arc - nondimensional - plus stream with paired transverse data",
    )
