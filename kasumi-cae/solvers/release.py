"""Dissipative planar release waves for the same compressed solid at T=1.

The gas, water and solid occupy X < -1, -1 < X < 0 and X > 0 in material
coordinates. Only the water and solid move by T=1. The two fluids start
at unit pressure and stretch and at rest. The solid starts with stretch
J0 and velocity U0. Wave speeds are signed. Total loss is dissipated
mechanical energy per unit reference area, prior to any thermal allocation.

Each branch also reports a second experiment (thin_layer) starting the
gas-water interface at X=-1/2. The incident shock reaches it before T=1,
sending a shock into the gas and a rarefaction back into the water. X is
a material coordinate. The physical location is called surface_position.

A split wave's intermediate stretch is y. The direct release is represented
by y = J0, with no compression front. The family box certifies every real
y in [0.600, 0.601], independently of the selected point examples.
"""

import argparse
import json
import sys
from fractions import Fraction as Q

from .cubic_flux import rational
from .impact_interval import I, precision
from .transmission import _text

J0, U0 = I(Q("0.68")), I(Q("0.54"))
FAMILY = I(Q("0.600"), Q("0.601"))
WEDGE = I(Q("2.04"), Q("2.06"))


def _pressure(j):
    return 1 / j**2 + 4 * j * (1 - j**2)


def _speed(a, b):
    """Positive solid secant speed, continuous even when a = b."""
    return (
        (1 / (a**2 * b) + 1 / (a * b**2) + 4 * (a**2 + a * b + b**2 - 1)) / 2
    ).sqrt()


def _contact(z):
    p = _pressure(z)
    if p.lo <= 1:
        raise ArithmeticError("水の圧縮を確認できません。")
    j = 1 / p.sqrt()
    return p, j, -((p - 1) * (1 - j) / 4).sqrt()


def _residual(y, z):
    _, _, u = _contact(z)
    a, b = _speed(J0, y), _speed(y, z)
    if not y.width:
        return U0 + (J0 - y) * a + (y - z) * b - u

    # Avoid losing the small difference between the two release paths
    # to interval dependency in y. With d = S(J0,z), A = J0-y, B = z-y,
    # C = z-J0, the pressure secants telescope to B b² = A a² + C d².
    # Hence (C d)² - (B b - A a)² = -A B (a-b)².
    direct_drop = (z - J0) * _speed(J0, z)
    split_drop = (z - y) * b - (J0 - y) * a
    gap = (J0 - y) * (z - y) * (a - b) ** 2 / (direct_drop + split_drop)
    return U0 - direct_drop - gap - u


def _root(y):
    # For fixed y, (z-y) S(y,z) = sqrt((z-y)(P(y)-P(z))/2) increases:
    # P strictly decreases for 0.6 ≤ y < z < 1. The water velocity also
    # increases as P(z) falls. Thus the continuous residual has at most
    # one zero for this y, and the two strict signs certify existence.
    if y.width:
        # A common bracket. Both signs are checked over the whole y interval.
        z = I(Q("0.980249"), Q("0.980253"))
    else:
        # Each endpoint has at most 24 significant digits so the printed
        # arguments are exactly those used in the residual checks.
        scale = 10**24
        lo, hi = 978 * 10**21, 982 * 10**21
        while hi - lo > 1:
            mid = (lo + hi) // 2
            f = _residual(y, I(Q(mid, scale)))
            if f.lo > 0:
                lo = mid
            elif f.hi < 0:
                hi = mid
            else:
                lo, hi = mid - 1, mid + 1
                break
        z = I(Q(lo, scale), Q(hi, scale))

    lower, upper = _residual(y, I(z.lo)), _residual(y, I(z.hi))
    if lower.lo <= 0 or upper.hi >= 0:
        raise ArithmeticError("接触速度の残差の両端で符号を確定できません。")
    return z, {"lower": _text(lower), "upper": _text(upper)}


def _wave(a, b, speed, mu, *, fluid_rho=4, expect_lax=True):
    """a is upstream, b is downstream. Compare magnitudes for the left shock."""

    def sound(j):
        if mu == 0:
            return (1 / (Q(fluid_rho, 2) * j**3)).sqrt()
        return (1 / j**3 + 2 * (3 * j**2 - 1)).sqrt()  # solid, density 2

    ca, cb, s = sound(a), sound(b), abs(speed)
    lax = ca.hi < s.lo and s.hi < cb.lo
    # A failed interval test alone cannot establish a Lax violation.
    if (expect_lax and not lax) or (not expect_lax and s.hi >= ca.lo):
        raise ArithmeticError("衝撃波の速度と音速の大小を確定できません。")
    rate = s * (a - b) ** 3 * (1 / (2 * a**2 * b**2) - Q(mu, 3) * (a + b))
    if rate.lo <= 0:
        raise ArithmeticError("正の力学的散逸を確認できません。")
    return rate, {
        "speed": _text(speed),
        "loss_rate": _text(rate),
        "sound_upstream": _text(ca),
        "sound_downstream": _text(cb),
        "strict_lax": lax,
    }


def _gas_velocity(r):
    return -((r**4 - 1) * (1 - 1 / r**2)).sqrt()


def _gas_match(k, u):
    """Match gas and water velocities at pressure r^4, with k^4 incident."""
    scale = 10**23  # 24 significant digits including the leading one
    sqrt2 = I(2).sqrt()

    def residual(r):
        # The gas velocity decreases, while the water rarefaction velocity
        # u + sqrt(2)*(r-k) increases with r. This residual increases strictly.
        return u + sqrt2 * (r - k) - _gas_velocity(r)

    def edge(lower):
        # Find the last strictly negative or first strictly positive tick.
        # For a family, both sign checks cover every possible incident state.
        a, b = scale, 11 * scale // 10
        while b - a > 1:
            mid = (a + b) // 2
            gap = residual(I(Q(mid, scale)))
            if gap.hi < 0 or (not lower and gap.lo <= 0):
                a = mid
            else:
                b = mid
        return Q(a if lower else b, scale)

    r = I(edge(True), edge(False))
    lo, hi = residual(I(r.lo)), residual(I(r.hi))
    if not (1 < r.lo <= r.hi < k.lo and lo.hi < 0 < hi.lo):
        raise ArithmeticError("気液界面の速度の一致を保証できません。")
    return r, {"lower": _text(lo), "upper": _text(hi)}


def _thin_layer(p, j, u, water_rate, solid_rate):
    g = Q(-1, 2)
    # The water shock has speed -sqrt(1+j)/(2j). Using its secant avoids
    # amplifying the interval width by dividing correlated jumps.
    impact = j / (1 + j).sqrt()
    remaining = 1 - impact
    k = p.sqrt().sqrt()
    r, residuals = _gas_match(k, u)
    gas_u = _gas_velocity(r)
    gas_speed = -r * (1 + r**2).sqrt()
    gas_rate, shock = _wave(I(1), 1 / r**2, gas_speed, 0, fluid_rho=1)
    gas_x = g + gas_speed * remaining
    # In the smooth fan the reference characteristic speed is a³/√2,
    # with a increasing from r to k. The fan dissipates no energy.
    left = g + r**3 / I(2).sqrt() * remaining
    right = g + k**3 / I(2).sqrt() * remaining
    if not (
        0 < impact.lo <= impact.hi < 1
        and gas_x.hi < g < left.lo <= left.hi < right.lo <= right.hi < 0
    ):
        raise ArithmeticError("希薄波と気体衝撃波の位置関係を保証できません。")
    return {
        "initial_surface": "-0.5",
        "impact_time": _text(impact),
        "r": _text(r),
        "residuals": residuals,
        "pressure": _text(r**4),
        "surface_velocity": _text(gas_u),
        "surface_position": _text(g + gas_u * remaining),
        "gas_shock": {**shock, "X": _text(gas_x)},
        "rarefaction": {"left_X": _text(left), "right_X": _text(right)},
        "total_loss": _text(solid_rate + water_rate * impact + gas_rate * remaining),
    }


def _states(point, y, branch):
    """Include both traces anywhere inside a published front enclosure."""
    states = []

    def add(region, stretch, velocity, pressure):
        # Every front emanates from (0,0). The kinematic jump condition
        # makes x = J X + u t continuous across the moving fronts.
        position = point * I(*map(Q, stretch)) + I(*map(Q, velocity))
        states.append(
            {
                "region": region,
                "J": stretch,
                "u": velocity,
                "p": pressure,
                "x": _text(position),
            }
        )

    waves = branch["waves"]
    water_lo, water_hi = map(Q, waves["water"]["speed"])
    release_lo, release_hi = map(Q, waves["release"]["speed"])
    p, u = branch["pressure"], branch["interface_displacement"]
    if point <= -1:
        add("gas", _text(I(1)), _text(I(0)), _text(I(1)))
    if -1 <= point <= water_hi:
        add("water_rest", _text(I(1)), _text(I(0)), _text(I(1)))
    if water_lo <= point <= 0:
        add("water_compressed", branch["water_stretch"], u, p)
    if 0 <= point <= release_hi:
        add("solid_released", branch["z"], u, p)
    initial_from = release_lo
    if "compression" in waves:
        initial_from, compression_hi = map(Q, waves["compression"]["speed"])
        if release_lo <= point <= compression_hi:
            add(
                "solid_compressed",
                _text(y),
                branch["intermediate_velocity"],
                _text(_pressure(y)),
            )
    if initial_from <= point:
        add("solid_initial", _text(J0), _text(U0), _text(_pressure(J0)))
    return states


def _branch(y, point):
    z, residuals = _root(y)
    p, j, u = _contact(z)
    water, release = u / (1 - j), _speed(y, z)
    direct = y == J0
    compression = None if direct else _speed(J0, y)
    if not (
        -1 < water.lo <= water.hi < 0
        and 0 < release.lo <= release.hi < WEDGE.lo
        and (direct or WEDGE.hi < compression.lo)
    ):
        raise ArithmeticError(
            "気液界面、衝撃波、伸びの積分区間の順序を確定できません。"
        )

    waves = {}
    kw, waves["water"] = _wave(I(1), j, water, 0)
    kr, waves["release"] = _wave(y, z, release, 3, expect_lax=direct)
    total, v, kc = kw + kr, U0, I(0)
    if compression is not None:
        kc, waves["compression"] = _wave(J0, y, compression, 3)
        total += kc
        v += (J0 - y) * compression

    result = {
        "y": _text(y) if y.width else str(y.lo),
        "z": _text(z),
        "residuals": residuals,
        "pressure": _text(p),
        "interface_displacement": _text(u),  # constant velocity over T=1
        "water_stretch": _text(j),
        "intermediate_velocity": _text(v),
        "total_loss": _text(total),
        "wedge_stretch_integral": _text(WEDGE.width * y),
        "waves": waves,
        "thin_layer": _thin_layer(p, j, u, kw, kr + kc),
    }
    if point is not None:
        result["point_states"] = _states(point, y, result)
    return result


def _floors(direct, split, keys):
    """Any single estimate misses at least one branch by half the gap."""
    floors = {}
    for key in keys:
        # Use the printed outward endpoints so the lower bounds can be
        # checked directly from the JSON, without the internal precision.
        a, b = map(Q, direct[key])
        c, d = map(Q, split[key])
        gap = max(c - b, a - d)
        if gap <= 0:
            raise ArithmeticError(f"{key} の解の分離を確認できません。")
        floors[key] = _text(I(gap / 2))[0]
    return floors


def _surface_guarantee(direct, first, last, reading):
    """Bound a single surface prediction on the complete thin-layer family.

    The Lean order theorem puts all split positions between the y=0.600
    and y=0.601 positions, with the direct position strictly above them.
    The bounds use printed outward endpoints, including any rounding.
    """

    def position(branch):
        return tuple(map(Q, branch["thin_layer"]["surface_position"]))

    lo, lo_upper = position(first)
    hi_lower, hi = position(direct)
    last_lower, last_upper = position(last)
    if not lo_upper < last_lower <= last_upper < hi_lower:
        raise ArithmeticError("水面位置の順序を確認できません。")

    centre = "-0.5289589847"
    radius = max(Q(centre) - lo, hi - Q(centre))
    best = I((hi_lower - lo_upper) / 2, (hi - lo) / 2)
    if radius > Q("0.0000090746") or best.lo < Q("0.0000090744"):
        raise ArithmeticError("水面の誤差が Lean の保証範囲から外れました。")
    result = {
        "prediction": centre,
        "worst_error_upper": _text(I(radius))[1],
        "minimax_radius": _text(best),
        "split_enclosure": _text(I(lo, last_upper)),
        "direct_enclosure": _text(I(hi_lower, hi)),
    }
    if reading is None:
        return result

    if not isinstance(reading, (list, tuple)) or len(reading) != 2:
        raise ValueError("水面の読みと絶対誤差上限を指定してください。")
    value, error = map(rational, reading)
    if error < 0:
        raise ValueError("水面の絶対誤差上限は非負にしてください。")
    # Overlap cannot certify existence. In particular a reading that
    # misses both enclosures must never be classified by the threshold.
    possible = [
        key
        for key, a, b in (("direct", hi_lower, hi), ("split", lo, last_upper))
        if value + error >= a and value - error <= b
    ]
    result["measurement"] = {
        "value": str(value),
        "error": str(error),
        "not_excluded": possible,
    }
    if error <= Q("0.0000085") and possible:
        decision = "direct" if value > Q("-0.5289585") else "split"
        if possible != [decision]:
            raise ArithmeticError("水面の判定と区間が矛盾しました。")
        result["measurement"]["pattern_if_model_holds"] = decision
    return result


def solve(intermediate=None, *, point=None, surface_reading=None):
    """Compare a direct release with the split family and selected examples.

    Supply optional exact decimal or fraction strings. The error floor
    on the wedge integral also applies to the L1 error of the stretch.
    A point query refers only to the original unit-depth experiment.
    A surface reading (value, absolute error) refers to the half-depth
    experiment. The surface certificate always covers the entire family.
    """
    examples = (FAMILY.lo, FAMILY.hi)
    if intermediate is not None:
        y = rational(intermediate)
        if not FAMILY.lo <= y <= FAMILY.hi:
            raise ValueError("中間の伸びは 0.600 以上 0.601 以下で指定してください。")
        examples = (y,)
    if point is not None:
        point = rational(point)

    with precision(256):
        direct = _branch(J0, point)

        def compare(y):
            branch = _branch(y, point)
            branch["error_floors"] = _floors(
                direct,
                branch,
                (
                    "pressure",
                    "interface_displacement",
                    "total_loss",
                    "wedge_stretch_integral",
                ),
            )
            branch["thin_layer"]["error_floors"] = _floors(
                direct["thin_layer"],
                branch["thin_layer"],
                (
                    "impact_time",
                    "pressure",
                    "surface_velocity",
                    "surface_position",
                    "total_loss",
                ),
            )
            return branch

        report = {
            "T": "1",
            "wedge": _text(WEDGE),
            "direct": direct,
            "split": [compare(I(y)) for y in examples],
            "split_family": compare(FAMILY),
        }
        ends = {Q(item["y"]): item for item in report["split"]}
        for y in (FAMILY.lo, FAMILY.hi):
            if y not in ends:
                ends[y] = _branch(I(y), None)
        report["thin_surface"] = _surface_guarantee(
            direct, ends[FAMILY.lo], ends[FAMILY.hi], surface_reading
        )
        if point is not None:
            report["point"] = str(point)
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--intermediate", help="二波解の中間の伸び（0.600～0.601）")
    parser.add_argument("--point", help="時刻 1 で調べる物質座標 X（小数または分数）")
    parser.add_argument(
        "--surface-reading",
        nargs=2,
        metavar=("POSITION", "ERROR"),
        help="薄い水層の時刻1における水面位置の読みと絶対誤差上限",
    )
    # argparse recognises negative decimals, but may treat -1/2 or -1e-3
    # as option names. The exact number parser ignores outer whitespace.
    args = parser.parse_args(
        [
            " " + token
            if token.startswith("-")
            and (token[1:2].isdigit() or token.startswith("-."))
            else token
            for token in sys.argv[1:]
        ]
    )
    try:
        report = solve(
            args.intermediate, point=args.point, surface_reading=args.surface_reading
        )
    except (ValueError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, separators=(",", ":")))


if __name__ == "__main__":
    main()
