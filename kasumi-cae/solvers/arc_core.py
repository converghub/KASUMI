"""Analytic caloric ledger for Rail.build with Rim's offset liquid.

Coordinates move at D=M-N.  The front has upstream X-Dt<0, downstream
X-Dt>0, and each has length L.  Rates below sum both streams unless
explicitly stated.  The independent evaluator encloses real expressions
from the formal model and is outside the Lean kernel.
"""

from fractions import Fraction as Q

from .arc import validate
from .arc_material import design
from .arc_profile import section
from .impact_core import (
    ONE,
    ZERO,
    Fluid,
    Resolution,
    confirm,
    positive,
    real_power,
    smaller,
    value,
)
from .impact_interval import I, precision


def traces(p):
    """Upstream gas at Y=-1/2, common sheared material and pressure jump."""
    gamma = value(p["gamma"])
    pressure = 1 / gamma
    gas = Fluid(ONE, pressure, gamma, ZERO, ONE, ZERO)
    material = Fluid(
        value(p["density"]),
        pressure,
        value(p["material_gamma"]),
        value(p["offset"]),
        value(p["capacity"]),
        value(p["energy"]),
    )
    jump = 2 * (value(p["shock_mach"]) ** 2 - 1) / (gamma + 1)
    return gas, material, jump


def _sigma(a, d):
    """Specific entropy jump divided by the local heat capacity."""
    return positive(
        (1 + d / a.P).log() - a.g * a.r(d).log(), "衝撃波のエントロピー増分"
    )


def _state(p, g, m, d, bits):
    """ImpactStableCeiling and ImpactFiberWindow, before integration."""
    n = p["shock_mach"]
    sigma = _sigma(m, d)
    scale = m.speed(d) * (m.P + d) / (m.r(d) * (m.g - 1))
    mechanical = d * m.load.v(d) / 2
    thermal = scale * sigma
    cap = smaller(mechanical, thermal)
    q = p["fraction"] * cap
    reference = m.heat(d)
    positive(q, "仮定した固体の衝撃加熱率")
    positive(cap - q, "固体の衝撃加熱率と上限の差")
    positive(cap - reference, "標準式と上限の差")

    return {
        **section(p, bits),
        "mach": p["mach"],
        "shock_mach": n,
        "D": p["mach"] - n,
        "jump": d,
        "pressure": g.p,
        "gap": p["tension"] / p["radius"],
        "curl": p["curl"],
        "curl_post": p["curl"] / g.r(d),
        "gas_ratio": g.r(d),
        "ratio": m.r(d),
        "J": 1 / m.r(d),
        "gas_sigma": _sigma(g, d),
        "material_sigma": sigma,
        "mechanical_cap": mechanical,
        "thermal_cap": thermal,
        "cap": cap,
        "rate": q,
        "reference_rate": reference,
    }


def _isentropic(a, d):
    """Mass flux times the isentropic specific energy increment."""
    rise = real_power(a.r(d), a.g - 1) - 1
    return a.speed(d) * a.P * rise / (a.g - 1) - a.pinf * a.load.v(d)


def _front(p, s, g, m, d):
    """Shock heating and pressure work. The arc is stationary."""
    t, r = p["duration"], p["radius"]
    exposure = 2 * t * r
    factor = 2 * t * g.heat(d)
    gas = factor * s["gas_weighted"]
    lower = factor * s["lower_weighted"]
    layer = exposure * s["reference_rate"]
    solid = exposure * s["rate"]
    # The gas and lower liquid have the same heat factor. Integrate
    # their union directly to keep the capillary correction out of it.
    floor = factor * s["weighted"] + layer
    width = exposure * s["cap"]
    shift = 2 * t * s["gap"] * g.load.v(d) * s["lower_weighted"]
    dry_work = 2 * t * s["weighted"] * _isentropic(g, d)
    known_work = dry_work - shift + exposure * _isentropic(m, d)
    upper_work = known_work + exposure * m.inp(d)
    return {
        "gas_shock": gas,
        "lower_shock": lower,
        "layer_shock": layer,
        "liquid_shock": lower + layer,
        "solid_shock": solid,
        "exposure": exposure,
        "reference": layer,
        "shock": floor + solid,
        "shock_lower": floor,
        "shock_upper": floor + width,
        "shock_center": floor + width / 2,
        "work": known_work + exposure * (m.inp(d) - s["rate"]),
        "work_lower": upper_work - width,
        "work_upper": upper_work,
        "work_center": upper_work - width / 2,
        "work_reduction": positive(shift, "円弧下の圧力補正による仕事の減少"),
        "width": width,
        "radius": width / 2,
    }


def _shear(p, m, post):
    """Volume sources in 0<Y<1 and 1<Y<2 plus the jump at Y=1."""
    t, r, length = p["duration"], p["radius"], p["length"]
    nu, alpha, k = p["nu"], p["alpha"], p["stiffness"]
    mass = 2 * length * r * (m.rho + post.rho)
    # Two unit layers, each integrating exp(-2t) for the relative drift.
    drag = mass * p["drift"] ** 2 * (1 - (-2 * t).exp())
    return {
        "drag": drag,
        "viscous": mass * alpha**2 * nu * t / 3,
        "solid": mass * alpha**2 * (nu - k * t / 2) * t * 7 / 3,
        "slip": mass * nu * alpha * p["slip"] * t,
    }


def _top_current(p, sign):
    """Integral in time of q_y / ρ at Y=2 for one stream."""
    t, nu, alpha = p["duration"], p["nu"], p["alpha"]
    kt = p["stiffness"] * t**2 / 2
    drift = p["drift"] ** 2 * (1 - (-2 * t).exp()) / 2
    return (
        (nu * t - kt) * alpha**2 * 8 / 3
        + 2 * (1 - sign * p["exchange"]) * drift
        + nu * alpha * p["slip"] * t
        + kt * alpha**2 / 3
    )


def _boundary(p, s, g, m, d):
    """Direct thermal flux ρ e (v-v_wall) + q on each exterior face.

    On X-Dt=±L the lower gas-like speed is N f / density_ratio.
    Volume energy in the offset liquid differs by the constant gap.
    The two Z faces have equal and opposite convection. Their heat flux
    is zero, as is the complete flux at the bottom. The only conductive
    export is at the top. No allocated heat or pressure work is an input.
    """
    r, length, t = p["radius"], p["length"], p["duration"]
    area, lower, gap = s["area"], s["lower_area"], s["gap"]
    n = p["shock_mach"]
    g1, m1 = g.post(d), m.post(d)

    def flow(air, material, speed):
        cold = n / air.rho * (air.energy * s["weighted"] + gap * s["lower_weighted"])
        return 2 * t * (cold + 2 * r * speed * material.energy)

    minus = -flow(g, m, m.speed(d))
    plus = flow(g1, m1, m.speed(d) - m.load.v(d))
    top = length * r * (m.rho + m1.rho) * (_top_current(p, 1) + _top_current(p, -1))
    # Integrate w_z over Y and t. The equal and opposite drift cancels.
    side = (
        2
        * length
        * (m.energy + m1.energy)
        * (p["alpha"] * (4 * t / 3 + p["nu"] * t**2) + p["slip"] * t)
    )
    # In the translating coordinates neither the region sizes nor ρe
    # depend on time. Recompute the endpoint integral by disjoint pieces.
    initial = (
        2
        * length
        * (
            (g.energy + g1.energy) * area
            + 2 * gap * lower
            + 2 * r * (m.energy + m1.energy)
        )
    )
    final = (
        2
        * length
        * sum(
            air.energy * (area - lower)
            + (air.energy + gap) * lower
            + 2 * r * material.energy
            for air, material in ((g, m), (g1, m1))
        )
    )
    return {
        "initial": initial,
        "final": final,
        "storage": ZERO,
        "x_minus": minus,
        "x_plus": plus,
        "axial": plus + minus,
        "z_minus": -side,
        "z_plus": side,
        "bottom": ZERO,
        "top": top,
        "exterior": plus + minus + top,
        "capillary_impulse": 4 * length * r * t * gap,
        "capillary_power": ZERO,
    }


def _entropy(p, s, m, d):
    """Net entropy outflow of each stream, using actual temperatures.

    Moving-frame mass flux is N/f below Y=0, Z above. The entropy
    increments are σ_g and cv σ_m/(4-Y±1), respectively. At the
    conducting layers entropy is advected, so the difference between
    the top and slip contributions is precisely bulk production.
    """
    t, r, length = p["duration"], p["radius"], p["length"]
    post = m.post(d)
    mass_over_temp = r * length * (m.rho / m.temp + post.rho / post.temp)
    cold = t * p["shock_mach"] * s["inverse_weighted"] * s["gas_sigma"]
    warm = t * r * m.load.z(d) * m.cv * s["material_sigma"]
    through = t * p["nu"] * p["alpha"] * p["slip"]
    out = {}
    for sign, name in ((1, "plus"), (-1, "minus")):
        shock = cold + warm * (I(4 + sign) / (2 + sign)).log()
        top = mass_over_temp * _top_current(p, sign) / (2 + sign)
        slip = mass_over_temp * through / (3 + sign)
        out["entropy_shock_" + name] = positive(shock, "衝撃面のエントロピー生成")
        out["entropy_slip_" + name] = positive(slip, "滑り面のエントロピー生成")
        out["entropy_bulk_" + name] = positive(top - slip, "体積エントロピー生成")
        out["entropy_" + name] = shock + top
    out["entropy"] = out["entropy_plus"] + out["entropy_minus"]
    return out


CHANNELS = ("shock", "drag", "viscous", "solid", "slip")
DEFECTS = {
    "endpoint_defect": "移動前後の内部エネルギー",
    "shock_defect": "四領域での衝撃加熱の積分",
    "axial_defect": "軸方向の流出と圧縮仕事・衝撃加熱",
    "top_defect": "上面の熱流出と抵抗・粘性・滑り加熱",
    "closure": "全境界の流出と内部変化・仕事・五つの加熱",
}
TOLERANCE = Q(1, 10**22)


def _budget(p, s, g, m, d):
    q = _front(p, s, g, m, d)
    shear = _shear(p, m, m.post(d))
    q.update(shear)
    q.update(_boundary(p, s, g, m, d))
    q.update(_entropy(p, s, m, d))
    for name in CHANNELS:
        positive(q[name], name)
    fixed = sum(shear.values())
    q["total"] = q["shock"] + fixed
    q["total_lower"] = q["shock_lower"] + fixed
    q["total_upper"] = q["shock_upper"] + fixed
    q["total_center"] = q["shock_center"] + fixed
    q["reference_total"] = q["total_lower"] + q["reference"]
    residuals = {
        "endpoint_defect": q["final"] - q["initial"] - q["storage"],
        "shock_defect": q["shock"]
        - q["gas_shock"]
        - q["liquid_shock"]
        - q["solid_shock"],
        "axial_defect": q["axial"] - q["work"] - q["shock"],
        "top_defect": q["top"] - fixed,
        "closure": q["storage"] + q["exterior"] - q["work"] - q["total"],
    }
    for key, label in DEFECTS.items():
        q[key] = confirm(residuals[key], label)
        if q[key].hi > TOLERANCE:
            raise Resolution(f"{label}の照合精度が不足しています。")
    return q


def evaluate(params):
    """Normalized decimal inputs. Retry when weak shocks cause cancellation."""
    validate(params)
    material = design(params)
    p = {k: value(v) for k, v in params.items() if k != "reinforcement"}
    g, m, d = traces(p)
    for bits in (224, 384, 640, 896):
        try:
            with precision(bits):
                state = _state(p, g, m, d, bits) | material
                return state, _budget(p, state, g, m, d), bits
        except (Resolution, ZeroDivisionError) as exc:
            why = str(exc)
    raise ValueError(why + " 物性と衝撃波マッハ数を確認してください。")
