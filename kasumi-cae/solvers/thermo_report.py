"""Exact values, directed decimal rounding and human-readable evidence."""

import csv
import io
from fractions import Fraction as Q

from .thermo_bounds import Bound
from .thermo_capped import Capped, Obstruction
from .thermo_case import Measured, check
from .thermo_surd import Surd, basis, rate_bracket


def exact(x):
    if type(x) is not Surd:
        return str(x)
    if not x.b:
        return str(x.a)
    d = basis(x)
    a, b = x.coefficients(d)
    term = ("" if abs(b) == 1 else f"{abs(b)} · ") + f"√{d}"
    if not a:
        return ("−" if b < 0 else "") + term
    return f"{a} {'−' if b < 0 else '+'} {term}"


def decimal(x, digits):
    """Format a finite base-ten expansion without passing through a float."""
    n = x * 10**digits
    if n.denominator != 1:
        raise ArithmeticError("指定桁数で正確に表示できません。")
    s = str(abs(n.numerator)).rjust(digits + 1, "0")
    if digits:
        s = (s[:-digits] + "." + s[-digits:]).rstrip("0").rstrip(".")
    return ("-" if n < 0 else "") + s


def _point(x, digits):
    lo, hi = x.bracket(digits)
    return {"exact": exact(x), "down": decimal(lo, digits), "up": decimal(hi, digits)}


def _window(a, b, digits):
    low, high = _point(a, digits), _point(b, digits)
    left, right = Q(low["down"]), Q(high["up"])
    return {
        "low": low,
        "high": high,
        "gridMid": decimal((left + right) / 2, digits + 1),
        "gridRadius": decimal((right - left) / 2, digits + 1),
    }


def _rate(x, mass, digits):
    lo, hi = rate_bracket(x, mass, digits)
    return {
        "exact": f"({exact(x)}) · √({mass})",
        "down": decimal(lo, digits),
        "up": decimal(hi, digits),
    }


def _price(k, n):
    if k >= 2 * n:
        return "圧力の下限" if k == 2 * n else "温度の下限"
    return f"点{k // 2 + 1} " + ("上側" if k % 2 else "下側")


def _cut(k, n):
    if k >= n * n:
        return "圧力の下限" if k == n * n else "温度の下限"
    return f"点{k // n + 1} 下側 ＋ 点{k % n + 1} 上側"


def _support(proof, n):
    if type(proof) is Measured:
        return [{"type": "測定済み", "items": [[f"点{proof.index + 1}", "1"]]}]
    if type(proof) is Bound:
        return [
            {
                "type": "内部エネルギー下限",
                "items": [[f"点{proof.tangent + 1} 接平面", "1"]],
            },
            {
                "type": "内部エネルギー上限",
                "price": [str(proof.price), str(proof.thermal)],
                "items": [[f"点{i + 1}", str(w)] for i, w in proof.weights],
            },
        ]
    if type(proof) is Capped:
        return [
            {
                "type": "内部エネルギー" + text,
                "price": [exact(end.pressure), exact(end.temperature)],
                "items": [[_price(i, n), exact(w)] for i, w in end.weights],
            }
            for text, end in (("下限", proof.lower), ("上限", proof.upper))
        ]
    if type(proof) is Obstruction:
        return [
            {
                "type": "両立しない制約の組",
                "items": [[_cut(i, n), str(w)] for i, w in proof.weights],
            }
        ]
    raise TypeError("証明書の型を確認してください。")


def _coordinates(c):
    # Normalize in rational arithmetic before rendering, so a large offset
    # in volume or entropy cannot make distinct points coincide on screen.
    xs, ys = [r.volume for r in c.data], [r.entropy for r in c.data]

    def fraction(x, values):
        low, high = min(values), max(values)
        return round((x - low) * 1000000 / (high - low))

    def position(x, y):
        return [fraction(x, xs), fraction(y, ys)]

    return {
        "volume": [str(min(xs)), str(max(xs))],
        "entropy": [str(min(ys)), str(max(ys))],
        "points": [position(x, y) for x, y in zip(xs, ys)],
        "query": position(*c.query),
    }


def quantize(bounds, digits):
    left = Q(bounds["low"]["down"]) * 10**digits
    right = Q(bounds["high"]["up"]) * 10**digits
    if left.denominator != 1 or right.denominator != 1 or right < left:
        raise ArithmeticError("丸め区間が指定された小数桁数と一致しません。")
    n, m = left.numerator, right.numerator

    def render(i):
        return decimal(Q(i, 10**digits), digits)

    return {
        "first": render((n + m) // 2),
        "last": render((n + m + 1) // 2),
        "radius": render((m - n + 1) // 2),
    }


def summary(c, proof):
    bounds = check(c, proof)
    digits = c.digits
    status = (
        "inconsistent"
        if bounds is None
        else "measured"
        if c.measured is not None
        else "open"
    )
    result = {
        "version": 1,
        "status": status,
        "query": list(map(str, c.query)),
        "measured": None if c.measured is None else c.measured + 1,
        "jump": str(c.b.energy - c.a.energy),
        "massSquared": str(c.mass_squared),
        "mass": _point(Surd(0, 1, c.mass_squared), digits),
        "support": _support(proof, len(c.data)),
        "map": _coordinates(c),
        "rows": len(c.data),
        "options": c.options(),
    }
    if bounds is not None:
        L, H = bounds
        a, b = c.b.energy - H, c.b.energy - L
        jump = c.b.energy - c.a.energy
        # Coordinates are for drawing only. The printed limits above and
        # below are computed directly from the exact endpoints.
        result["workBand"] = [
            int(((x - c.a.energy) / jump).bracket(6)[i] * 1000000)
            for i, x in enumerate((L, H))
        ]
        result["energy"] = _window(L, H, digits)
        result["heat"] = _window(a, b, digits)
        result["work"] = _window(L - c.a.energy, H - c.a.energy, digits)
        result["rate"] = {
            "low": _rate(a, c.mass_squared, digits),
            "high": _rate(b, c.mass_squared, digits),
        }
        for key in ("heat", "rate"):
            result[key]["quantized"] = quantize(result[key], digits)
    return result


def bounds_csv(report):
    f = io.StringIO(newline="")
    out = csv.writer(f, lineterminator="\n")
    out.writerow(["status", "quantity", "endpoint", "exact", "down", "up"])

    def say(key, end, entry):
        out.writerow(
            [report["status"], key, end, entry["exact"], entry["down"], entry["up"]]
        )

    say("mass", "value", report["mass"])
    if report["status"] != "inconsistent":
        for key in ("heat", "work", "energy", "rate"):
            for end in ("low", "high"):
                say(key, end, report[key][end])
    return f.getvalue()
