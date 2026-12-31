"""WP 52. Locate the largest power ambiguity under bounded entropy noise.

  python3 examples/power.py terminal 1 8 1/500
  python3 examples/power.py cutoff 1 8 1e-12 --json
  python3 examples/power.py peak 1 8 1/500 1e-12

B >= 1 is the thermal baseline. T > 0 is the horizon.
m is the terminal amplitude gap, in [0, T²/(4(1+T²))]. It is related
to the noise radius eta by m²(1-m²) = B(B+1)(exp(2 eta)-1) up to
saturation. Supply m directly. A peak width bounds the cost loss.
The distance to a maximizing time can remain unknown.

Inputs are exact integers, fractions or decimal literals. The CLI limits
each reduced numerator and denominator to 128 bits, each trimmed token to 128
characters and decimal exponents to ±128. Exit 0 means success.
Exit 1 means the terminal command found a strictly better time. Exit 2
is an input error, including cutoff for T <= 1 (no finite noise limit).

The rational algorithms follow Kasumi.Onset.Power.Decision in Lean.
The Python implementation and command-line interface are tested separately.
"""
import argparse
from fractions import Fraction as Q
from itertools import zip_longest
import json
from math import gcd, lcm
import re
import sys

if __package__:
    from . import drive
else:
    import drive


# Coefficients in ascending degree. The zero polynomial is (). Keep
# relative scales during construction, clear denominators only for signs.
def _trim(p):
    n = len(p)
    while n and not p[n-1]:
        n -= 1
    return tuple(p[:n])


def _add(p, q, factor=1):
    return _trim([x+factor*y for x, y in zip_longest(p, q, fillvalue=0)])


def _scale(p, x):
    return tuple(x*v for v in p) if x else ()


def _mul(p, q):
    if not p or not q:
        return ()
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                if y:
                    out[i+j] += x*y
    return tuple(out)


def _derivative(p):
    return tuple(i*x for i, x in enumerate(p) if i)


def _primitive(p):
    """Remove a positive common factor, preserving every sign."""
    d = gcd(*p)
    return tuple(x//d for x in p) if d else ()


def _integers(p):
    d = lcm(*(x.denominator for x in p))
    return _primitive(_trim([x.numerator*(d//x.denominator) for x in p]))


def _successor(p, q):
    """A positive multiple of minus the remainder over the rationals."""
    while len(p) >= len(q):
        a, b = p[-1], q[-1]
        d = gcd(a, b)
        scale = abs(b)//d
        multiple = (a if b > 0 else -a)//d
        k = len(p)-len(q)
        r = [x*scale for x in p[:-1]]
        for i, x in enumerate(q[:-1], start=k):
            r[i] -= multiple*x
        p = _primitive(_trim(r))
    return _scale(p, -1)


def _sign(x):
    return (x > 0) - (x < 0)


def _homogeneous(p, x):
    """Evaluate d^degree p(n/d) for a rational x=n/d."""
    n, d = x.numerator, x.denominator
    value, power = 0, 1
    for c in reversed(p):
        value = value*n + c*power
        power *= d
    return value


# sqrt(1/3) is the only irrational endpoint needed here.
_CREST = object()


def _value_sign(p, x):
    if x is not _CREST:
        return _sign(_homogeneous(p, x))
    # p(crest) = a + b*sqrt(1/3) after clearing a common power of 3.
    a = _homogeneous(p[::2], Q(1, 3))
    b = _homogeneous(p[1::2], Q(1, 3))
    if len(p) % 2:
        b *= 3
    if a*b >= 0:
        return _sign(a+b)
    return _sign(a)*_sign(3*a*a - b*b)


def _inward(p, x, direction):
    side = 1
    while p:
        sign = _value_sign(p, x)
        if sign:
            return sign*side
        p = _derivative(p)
        side *= direction
    return 0


def _query(p, r, a, b):
    """Twice the sum of signs of r over distinct roots of p in (a,b).

    Use the signed remainder chain of p and p' r. Its last nonzero
    degree also detects simple roots when r=1.
    """
    q = _mul(_derivative(p), r)
    left, right = _inward(p, a, 1), _inward(p, b, -1)
    score = 0
    while q:
        u, v = _inward(q, a, 1), _inward(q, b, -1)
        score += right*v - left*u
        left, right = u, v
        p, q = q, _successor(p, q)
    return score, len(p) == 1


def _test(p, a, b):
    """Return nonnegativity on [a,b] and, if accepted, contact on [a,b)."""
    left = _value_sign(p, a)
    if left < 0 or _value_sign(p, b) < 0:
        return False, False
    if left > 0:
        roots, simple = _query(p, (1,), a, b)
        if not roots:
            return True, False
        if simple:
            return False, False
    # Stationary values, including repeated roots. The difference between
    # the sign sums for p² and p counts negative values with weight two.
    dp = _derivative(p)
    passed = _query(dp, _mul(p, p), a, b)[0] == _query(dp, p, a, b)[0]
    return passed, passed


def _hit(p, q, x):
    return _value_sign(p, x) > 0 and _value_sign(q, x) > 0


def _reachable(p, q, a, b, splits=16):
    """Do p and q have a common strictly positive point in [a,b], a < b?"""
    if _hit(p, q, a) or _hit(p, q, b) or _hit(p, q, (a+b)/2):
        return True
    if (_value_sign(p, a) > 0 and _value_sign(p, b) > 0
            and not _query(p, (1,), a, b)[0]):
        return not _test(_scale(q, -1), a, b)[0]
    if _test(_scale(p, -1), a, b)[0] or _test(_scale(q, -1), a, b)[0]:
        return False
    # Try simpler one-polynomial proofs on the two closed halves before
    # building a high-degree chain. At depth zero the full joint sign test
    # still decides the question. The split budget changes only runtime.
    if splits > 0:
        c = (a+b)/2
        return (_reachable(p, q, a, c, splits-1)
                or _reachable(p, q, c, b, splits-1))
    # With no endpoint hit, any positive region has a stationary point
    # of pq. At each such point, u*v*(1+u)*(1+v) selects u=v=1, where
    # u, v are the signs of p, q.
    r = _mul(p, q)
    dp = _derivative(r)
    return sum(_query(dp, _mul(r, s), a, b)[0] for s in ((1,), p, q, r)) != 0


def _witness(p, q, a, b):
    """Follow Lean's left-first bisection, including endpoint tie breaking."""
    if a >= b or not _reachable(p, q, a, b):
        return None
    if _hit(p, q, a):
        return a
    if _hit(p, q, b):
        return b
    while True:
        c = (a+b)/2
        if _hit(p, q, c):
            return c
        if _reachable(p, q, a, c):
            b = c
        else:
            a = c


def _clock(t):
    return t*t / (4*(1+t*t))


def _rate(t):
    return t / (2*(1+t*t)**2)


def _gain(x):
    return x*x*(1-x*x)


_W = (0, 1, 0, 1)
_W2 = _mul(_W, _W)
_CUBIC = (0, 0, 0, 1)
_SEXTIC = (1, 0, 3, 0, 3, 0, 1)


def _block(B, x):
    xx = _mul(x, x)
    return _mul(_add(_scale(_W2, B), xx), _add(_scale(_W2, B+1), xx, -1))


def _constraints(B, T, m, c):
    """F(t) > c iff both capacity and excess are positive (price_test)."""
    A = B*(B+1)
    lag = _add(_scale(_W, _clock(T)), _CUBIC, Q(-1, 4))
    capacity = _add(_CUBIC, _SEXTIC, -8*c)
    excess = _add(_scale(_block(B, lag), A+_gain(m)),
                  _block(B, _add(lag, _SEXTIC, 2*c)), -A)
    return _integers(capacity), _integers(excess)


def _critical(T):
    return 2*_clock(T)/(3*T*T-1)


def _decision(B, T, m):
    if T <= 1 or not m:
        return True, False
    cap = _critical(T)
    if m > cap:
        return False, False
    if 3*(T*T-1)**2 <= 4:
        return True, m == cap
    # The terminal record is minus the excess at c = F(T).
    _, q = _constraints(B, T, m, _rate(T)*m)
    passed, touch = _test(_scale(q, -1), _CREST, T)
    return passed, passed and (m == cap or touch)


def _winning_time(B, T, m, c):
    # Called only after excluding terminal optimality, hence T > 1.
    time = _witness(*_constraints(B, T, m, c), Q(1, 2), T)
    if time is None or not 0 < time < T:
        raise RuntimeError("inconsistent strict improvement over the terminal cost")
    return time


def _parameters(B, T):
    B, T = map(drive._rational, (B, T))
    if B < 1 or T <= 0:
        raise ValueError("expected B >= 1 and T > 0")
    return B, T


def _observation(B, T, m):
    B, T = _parameters(B, T)
    m = drive._rational(m)
    if not 0 <= m <= _clock(T):
        raise ValueError("m must lie in [0, T²/(4(1+T²))]")
    return B, T, m


def _width(width):
    width = drive._rational(width)
    if width <= 0:
        raise ValueError("width must be strictly positive")
    return width


def terminal(B, T, m):
    """Decide terminal optimality and equality at the sharp noise cutoff."""
    B, T, m = _observation(B, T, m)
    passed, boundary = _decision(B, T, m)
    endpoint = _rate(T)*m
    counter = None if passed else _winning_time(B, T, m, endpoint)
    return dict(B=B, T=T, m=m, endpoint=endpoint, terminal=passed,
                boundary=boundary, counter_time=counter)


def cutoff(B, T, width):
    """Enclose the sharp amplitude in [lo,hi] and noise in [lo,hi)."""
    B, T = _parameters(B, T)
    if T <= 1:
        raise ValueError("cutoff requires T > 1 because every noise level passes for T <= 1")
    width = _width(width)
    n = (1//width + 1).bit_length()-1
    lo = hi = _critical(T)
    if not _decision(B, T, hi)[0]:
        lo = Q(0)
        for _ in range(n):
            mid = (lo+hi)/2
            if _decision(B, T, mid)[0]:
                lo = mid
            else:
                hi = mid

    # Alternating series for log(1+u)/2 at the lower amplitude. Include
    # both truncation and bisection errors before rounding to a dyadic grid.
    u = _gain(lo)/(B*(B+1))
    term, series = Q(1), Q(0)
    for i in range(1, n+1):
        term *= -u
        series -= term/(2*i)
    grid = 16 << n
    j = (grid*series)//1
    noise = max(Q(0), Q(j-1, grid)), Q(j+2, grid)
    return dict(B=B, T=T, requested_width=width, levels=n,
                amplitude=(lo, hi), noise=noise)


def peak(B, T, m, width):
    """Choose t with F(T) <= low <= F(t) <= max F <= high, high-low < width."""
    B, T, m = _observation(B, T, m)
    width = _width(width)
    passed, _ = _decision(B, T, m)
    lo = hi = _rate(T)*m
    time = T
    if not passed:
        A, R = B*(B+1), _clock(T)
        if (A+_gain(R))*A <= (A+_gain(m))*(A+_gain(R-Q(1, 8))):
            time = Q(1)
            lo = hi = Q(1, 64)
        else:
            hi = m/4
            n = (m//(2*width) + 1).bit_length()-1
            for _ in range(n):
                mid = (lo+hi)/2
                if _reachable(*_constraints(B, T, m, mid), Q(1, 2), T):
                    lo = mid
                else:
                    hi = mid
            time = _winning_time(B, T, m, lo)
    return dict(B=B, T=T, m=m, requested_width=width, terminal=passed,
                time=time, cost=(lo, hi), loss_bound=hi-lo)


def _token(raw):
    s = raw.strip()
    if len(s) > 128:
        raise argparse.ArgumentTypeError("numeric input exceeds 128 characters")
    match = re.fullmatch(r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)"
                         r"(?:[eE]([+-]?[0-9]+))?)", s)
    if not match:
        raise argparse.ArgumentTypeError("expected an integer, fraction or decimal")
    if abs(int(match[1] or 0)) > 128:
        raise argparse.ArgumentTypeError("decimal exponent outside [-128,128]")
    try:
        x = Q(s)
    except ZeroDivisionError:
        raise argparse.ArgumentTypeError("zero denominator") from None
    if max(x.numerator.bit_length(), x.denominator.bit_length()) > 128:
        raise argparse.ArgumentTypeError("reduced numerator or denominator exceeds 128 bits")
    return x


def _report(result):
    if "amplitude" in result:
        lo, hi = map(drive._exact, result["amplitude"])
        print(f"Sharp amplitude in [{lo}, {hi}]")
        lo, hi = map(drive._exact, result["noise"])
        print(f"Sharp noise in [{lo}, {hi})")
        return
    print("Terminal maximum", "yes" if result["terminal"] else "no")
    if "boundary" in result:
        print("Sharp noise boundary", "yes" if result["boundary"] else "no")
        print("Terminal cost", drive._exact(result["endpoint"]))
        if result["counter_time"] is not None:
            print("Strictly better time", drive._exact(result["counter_time"]))
    else:
        lo, hi = map(drive._exact, result["cost"])
        print("Selected time", drive._exact(result["time"]))
        print(f"Selected cost and maximum in [{lo}, {hi}]")
        print("Cost loss at most", drive._exact(result["loss_bound"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(required=True)
    for fn, names, help_text in (
        (terminal, ("B", "T", "m"), "test terminal optimality and the sharp noise boundary"),
        (cutoff, ("B", "T", "width"), "enclose both sharp cutoffs for T > 1"),
        (peak, ("B", "T", "m", "width"), "select a time with a guaranteed cost loss bound"),
    ):
        cmd = sub.add_parser(fn.__name__, help=help_text, description=help_text,
                             allow_abbrev=False)
        cmd.set_defaults(fn=fn, names=names)
        for name in names:
            cmd.add_argument(name, type=_token)
        cmd.add_argument("--json", action="store_true", help="exact fractions as JSON strings")

    # argparse otherwise interprets negative fractions as options.
    argv = [" "+s if len(s) > 1 and s[0] == "-" and s[1] in "0123456789."
            else s for s in sys.argv[1:]]
    args = parser.parse_args(argv)
    try:
        result = args.fn(*(getattr(args, name) for name in args.names))
    except ValueError as exc:
        parser.error(str(exc))
    if args.json:
        print(json.dumps(result, default=drive._exact, indent=2))
    else:
        _report(result)
    return 1 if args.fn is terminal and not result["terminal"] else 0


if __name__ == "__main__":
    sys.exit(main())
