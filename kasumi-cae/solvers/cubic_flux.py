"""Reference-free normal-shock calorimetry for ideal and stiffened gases.

The flux is downstream internal energy per volume in excess of isentropic
compression to the same density, times the downstream transport speed.
The scale B uses the actual normal velocity drop. Mach numbers are upstream
normal speeds relative to the shock, divided by the upstream sound speed.

All decisions use exact rational arithmetic. The rational bounds are the
finite-series bounds of Kasumi.Impact.CubicFlux. This implementation is
separate from Lean. Public physical inputs have at most 64 decimal digits
per reduced numerator and denominator, with at most 256 retained terms.
"""

import re
from decimal import ROUND_CEILING, ROUND_FLOOR, Context, Decimal
from fractions import Fraction as Q
from math import ceil, factorial, floor, isqrt

MAX_TERMS = 256
_NUMBER = re.compile(
    r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]{1,3})?)"
)


def _value(x, digits=64):
    if type(x) not in (int, Q):
        raise ValueError("厳密な整数または分数で指定してください。")
    if max(abs(x.numerator), x.denominator) >= 10**digits:
        raise ValueError(f"分子・分母は各{digits}桁以内にしてください。")
    return Q(x)


def rational(s: str) -> Q:
    """Parse a compact decimal, integer or fraction without a binary64 step."""
    if type(s) is not str or len(s) > 160 or not _NUMBER.fullmatch(s.strip()):
        raise ValueError("整数・小数・分数で入力してください。例 1.4, 7/5")
    try:
        x = Q(s.strip())
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("分数表記と分母を確認してください。") from exc
    return _value(x)


def _alpha(g, terms):
    if type(terms) is not int or not 0 <= terms <= MAX_TERMS:
        raise ValueError(f"項数は0〜{MAX_TERMS}の整数で指定してください。")
    g = _value(g)
    if g <= 1:
        raise ValueError("比熱比は1より大きな値で指定してください。")
    return 2 / (g + 1)


def _strength(mach):
    mach = _value(mach)
    if mach <= 1:
        raise ValueError("衝撃波に対する上流の法線マッハ数は1を超える値が必要です。")
    return 1 - 1 / mach**2


def _rates(alpha, n):
    # The successive ratios a_(k+1) / a_k for k >= n lie between these.
    r = (2 + (n + 1) * alpha) / (n + 4)
    return min(r, alpha), max(r, alpha)


def _polynomial(alpha, n, y):
    """For fixed y, evaluate either rational envelope at w=x/y.

    Write alpha=a/b. D=(by)^n (n+3)!/6 is a common denominator for
    a_k/y^k, k=0,...,n. Each exact division consumes a remaining factor
    of D. The same integer coefficients serve both inverse bisections.
    """
    a, b = alpha.as_integer_ratio()
    by = b * y
    d = by**n * (factorial(n + 3) // 6)
    weights = [2 * d]
    for k in range(1, n + 1):
        weights.append(weights[-1] // (by * (k + 3)) * (2 * b + k * a))
    tail = weights.pop()
    weights.reverse()

    def envelope(x, rate):
        # p/D = P_n(w), tail*x^n/D = a_n*w^n, den/scale = 1-rate*w.
        p = 0
        for c in weights:
            p = p * x + c
        scale = y * rate.denominator
        den = scale - x * rate.numerator
        q = y * d * den
        return 3 * q - (y - x) * (p * den + tail * x**n * scale), q

    return envelope


def _bounds(alpha, w, terms):
    if alpha == Q(2, 3):
        return (1 / (1 - alpha * w),) * 2
    lo, hi = _rates(alpha, terms)
    f = _polynomial(alpha, terms, w.denominator)
    return Q(*f(w.numerator, hi)), Q(*f(w.numerator, lo))


def bounds(g: Q, mach: Q, terms: int) -> tuple[Q, Q]:
    """Enclose q/B, where B=(g+1) rho drop^3/12, for a known Mach number."""
    return _bounds(_alpha(g, terms), _strength(mach), terms)


def inverse(g: Q, ratio: Q, terms: int, *, bits: int = 64) -> tuple[Q, Q]:
    """Enclose the unique w=1-1/Mach^2 for a given heat ratio in (1,3).

    The reduced ratio numerator and denominator can each have 400 digits.
    Intersect the analytic zero-term inverse with two independent searches.
    Only a proven upper heat bound below the measurement can raise the
    lower endpoint in w, and conversely for the upper endpoint. Use
    1..128 bits of bisection precision, with up to 224 additional grid
    bits for a narrow initial bracket. This does not bound the series error.
    """
    alpha = _alpha(g, terms)
    ratio = _value(ratio, 400)  # accommodate heat/B for all physical inputs
    if not 1 < ratio < 3:
        raise ValueError("加熱流束と基準値の比は1より大きく3未満にしてください。")
    if type(bits) is not int or not 1 <= bits <= 128:
        raise ValueError("逆算の分割精度は1〜128ビットの整数で指定してください。")

    def root(t):
        return (ratio - 1) / (2 - t * (3 - ratio))

    left, right = map(root, _rates(alpha, 0))
    if not terms or left == right:
        return left, right
    # Refine relative to the initial bracket so a large Mach number can be
    # resolved even when 1-w is below 2^-bits. Clipping the search to the
    # initial bracket leaves at most 2^bits + 2 grid intervals to search.
    width = right - left
    extra = width.denominator.bit_length() - width.numerator.bit_length() - 1
    y = 1 << (bits + min(224, max(0, extra)))
    start, stop = floor(left * y), ceil(right * y)
    f = _polynomial(alpha, terms, y)

    def search(t, lower):
        a, b = start, stop
        while a + 1 < b:
            x = (a + b) // 2
            p, q = f(x, t)
            residual = p * ratio.denominator - q * ratio.numerator
            if residual == 0:
                return Q(x, y)
            if residual < 0:
                a = x
            else:
                b = x
        return Q(a if lower else b, y)

    lo, hi = _rates(alpha, terms)
    return max(left, search(lo, True)), min(right, search(hi, False))


def _interval(lo, hi):
    """Outward 36-digit text, independent of the caller's decimal context."""

    def render(x, mode):
        # A series endpoint can contain tens of thousands of integer digits.
        # First round out on a decimal grid retaining at least 36 significant
        # digits. If the denominator has k extra bits, x > 2^(-k-1) and 8 < 10.
        # Rounding out again on the coarser decimal grid keeps the direction.
        a, b = x.as_integer_ratio()
        shift = 36 + max(0, (b.bit_length() - a.bit_length()) // 3)
        scaled, remainder = divmod(a * 10**shift, b)
        if mode == ROUND_CEILING and remainder:
            scaled += 1
        ctx = Context(prec=36, rounding=mode, capitals=0)
        return ctx.to_sci_string(ctx.normalize(ctx.scaleb(Decimal(scaled), -shift)))

    return [render(lo, ROUND_FLOOR), render(hi, ROUND_CEILING)]


def _mach(w, upper):
    # Round the positive square root by integer comparisons before display.
    unit = 10**48
    target = w.denominator * unit**2
    den = w.denominator - w.numerator
    m = isqrt(target // den)
    return Q(m + int(upper and m * m * den < target), unit)


def evaluate(
    g: Q, rho: Q, drop: Q, mach: Q | None, terms: int, heat: Q | None = None
) -> dict:
    """Return exact scalar strings and outward decimal intervals.

    Without Mach the exact heat set is (B,3B) and minimax applies before
    using any measured heat. With Mach we report closed outer bounds.
    The recovered effective pressure is upstream p + p_inf.
    'exact' means the unrounded bounds coincide. Agreement with a
    nontrivial closed enclosure alone leaves compatibility undetermined.
    """
    alpha = _alpha(g, terms)
    rho, drop = _value(rho), _value(drop)
    if rho <= 0 or drop <= 0:
        raise ValueError("上流密度と法線速度の低下量は正の値で指定してください。")
    base = (g + 1) * rho * drop**3 / 12
    measured = None if heat is None else _value(heat) / base
    state = minimax = inverse_w = inverse_mach = None
    if mach is None:
        lo, hi = Q(1), Q(3)
        minimax = {"estimate": str(2 * base), "abs_error": str(base)}
    else:
        w = _strength(mach)
        lo, hi = _bounds(alpha, w, terms)
        x = alpha * w
        rise = rho * drop**2 / x
        state = {
            "w": str(w),
            "compression": str(1 / (1 - x)),
            "pressure_rise": str(rise),
            "effective_pressure": str(rise * (1 - w) / (g * x)),
        }

    status = "unchecked"
    if measured is not None:
        if mach is None and 1 < measured < 3:
            status = "compatible"
            a, b = inverse(g, measured, terms)
            inverse_w = _interval(a, b)
            inverse_mach = _interval(_mach(a, False), _mach(b, True))
        elif mach is None or not lo <= measured <= hi:
            status = "excluded"
        else:
            status = "compatible" if lo == hi else "undetermined"

    return {
        "input": {
            "gamma": str(g),
            "rho": str(rho),
            "drop": str(drop),
            "mach": None if mach is None else str(mach),
            "terms": terms,
            "heat": None if heat is None else str(heat),
        },
        "baseline": str(base),
        "correction": _interval(lo, hi),
        "heat": _interval(lo * base, hi * base),
        "open": mach is None,
        "exact": lo == hi,
        "minimax": minimax,
        "state": state,
        "compatibility": status,
        "inverse_w": inverse_w,
        "inverse_mach": inverse_mach,
    }
