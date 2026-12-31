"""Rational kernels corresponding to WP 54, using only the standard library.

The variables in the formulas are dimensionless. No floating point value
is accepted or used. Resource limits belong to this evaluator, not to the
mathematical existence theorem.
"""
from fractions import Fraction as Q
from math import ceil

if __package__:
    from . import drive, wave
else:
    import drive
    import wave


MAX_BITS = 16384


def _budget(bits):
    if bits > MAX_BITS:
        raise wave.WorkLimit(f"more than {MAX_BITS} precision bits in one kernel")
    return bits


def _guard(q):
    # Lean Nat.log2(0) = 0, and the extra bit is required even below 1.
    return max(1, (q // 1).bit_length())


def _up(value):
    return (max(1, value) - 1).bit_length()


def exponential(r, bits):
    """Numeric.exponential. Absolute error at most 2**(-bits)."""
    r = drive._rational(r)
    _budget(wave._natural(bits, "bits"))
    if not r:
        return Q(1)
    if r <= -bits:
        return Q(0)
    s = _up(ceil(abs(r)))
    d = _budget(bits + 3 + s + 2*max(0, ceil(r)))
    unit = 1 << d
    n = factorial = 1
    while unit*(n+1) > factorial*n:
        n += 1
        factorial *= n
    a = abs(r.numerator)
    c = r.denominator << s
    z = 0
    for i in range(n, 0, -1):
        z = unit + (a*z)//(c*i)
    for _ in range(s):
        z = z*z // unit
    top, bot = (z, unit) if r >= 0 else (unit, z)
    base = 1 << (bits+1)
    return Q((top*base)//bot, base)


def _odd(t, n, x):
    unit = 1 << t
    a, b = x.numerator, x.denominator
    z = 0
    for i in range(2*n-1, 0, -2):
        z = (a*b*unit - a*a*z*i)//(b*b*i)
    return Q(z, unit)


def angle(r, bits):
    """Numeric.angle for the general cut-cell quadrature."""
    r = drive._rational(r)
    _budget(wave._natural(bits, "bits")+4)
    y, n = abs(r), 0
    while y > Q(1, 4):
        y = (2*y-1)/(y+2)
        n += 1
    z = n*_odd(bits+4, (bits+5)//2, Q(1, 2)) + _odd(bits+4, (bits+6)//4, y)
    base = 1 << (bits+1)
    return Q((z*base)//1, base) * (-1 if r < 0 else 1)


def integral(R, k, bits):
    """Centered quartic moment, including the zero-frequency branch."""
    R, k = map(drive._rational, (R, k))
    if R <= 0:
        raise ValueError("R must be positive")
    wave._natural(bits, "bits")
    if k == 0:
        return 16*R/15
    a = k*R
    l, r = a*a-3*a+3, a*a+3*a+3
    g = 8*R/a**5
    precision = bits + _guard(abs(g)*(abs(l)+abs(r)))
    return g*(exponential(a, precision)*l - exponential(-a, precision)*r)


def product(R, a, b, bits):
    """Two moment factors, with a pilot estimate for each factor."""
    wave._natural(bits, "bits")
    p = bits + _guard(abs(integral(R, a, 0)) + abs(integral(R, b, 0)) + 3)
    return integral(R, a, p) * integral(R, b, p)


def allocate(weights, tau):
    """Least sum of requested bits for sum(w_i 2^-j_i) strictly below tau."""
    w = tuple(map(drive._rational, weights))
    tau = drive._rational(tau)
    if not w or tau <= 0 or min(w) < 0:
        raise ValueError("expected nonnegative weights and positive tolerance")
    n = len(w)
    for k in range(_up(n), -1, -1):
        j = [((x*(1 << k))//tau).bit_length() for x in w]
        d = [x/(1 << _budget(b)) for x, b in zip(w, j, strict=True)]
        if sum(d) >= tau or k == 0:
            break
    for _ in range(n):
        if sum(d) < tau:
            break
        i = d.index(max(d))
        j[i] += 1
        d[i] /= 2
    if sum(d) >= tau:
        raise ArithmeticError("allocation exceeded its proved search interval")
    return tuple(j)


def roof(a, n):
    """Power of two enclosing the positive real n-th root within a factor 2."""
    a = drive._rational(a)
    if a <= 0 or not wave._natural(n, "degree"):
        raise ValueError("positive argument and root degree required")
    if a >= 1:
        return Q(1 << _budget(((a//1).bit_length()-1)//n + 1))
    return Q(1, 1 << _budget(((1//a).bit_length()-1)//n))


def cap(k, d):
    """With x the relative Mach strength, v/4 < x-1 <= v."""
    k, d = map(drive._rational, (k, d))
    a = d-drive.THRESHOLD
    if k < 0 or a <= 0:
        raise ValueError("exact inversion requires k >= 0 and d > 1/2")
    v = min(3*a/4, roof(3*a/2, 2))
    return min(v, roof(9*a/(2*k), 3)) if k else v


def refinements(k, d, radius):
    """Yield (iteration count, upper iterate) starting after four bisections."""
    k, d, radius = map(drive._rational, (k, d, radius))
    if radius <= 0:
        raise ValueError("relative Mach tolerance must be positive")
    v = cap(k, d)
    count = _up((v//(2*radius)).bit_length())
    lo, hi = 1+v/4, 1+v
    for _ in range(4):
        mid = (lo+hi)/2
        if drive.response(k, mid) <= d:
            lo = mid
        else:
            hi = mid
    yield 0, hi
    for step in range(1, count+1):
        sq = hi*hi
        slope = 4*hi/3 + k*2*(sq-1)**2*(3*sq**2+13*sq+2)/(9*sq*(sq+2)**2)
        y = hi - (drive.response(k, hi)-d)/slope
        mesh = v / (16 << _budget(1 << step))
        hi = 1 + mesh*ceil((y-1)/mesh)
        yield step, hi


def exposure(R, s):
    """Time integral of the two quartics restricted to the sheet."""
    R, s = map(drive._rational, (R, s))
    if R <= 0:
        raise ValueError("R must be positive")
    u = Q(1)/max(1, abs(s))
    z = s*s
    return 2*R*(u - 2*(1+z)*u**3/3 + (1+4*z+z*z)*u**5/5
                - 2*(z+z*z)*u**7/7 + z*z*u**9/9)


def _parts(R, flow, x):
    R, x = map(drive._rational, (R, x))
    M, Y, Z, b, a = wave._vector(flow, 5, "flow")
    if min(M, b, a) < 0 or R <= 0 or x <= 1:
        raise ValueError("require R > 0, center > 1 and nonnegative M, b, a")
    W, w, y = 16*R/15, exposure(R, M-x), b*b+a*a
    A = drive.heat(x)*w
    q = (x+2/x)/3
    B = -8*W**2*x*(q+x)
    C = 5*W**2*(q**2+x*x)
    D = 4*W**3
    beta = x*(x*x-1)/(x*x+2)*w
    area = w*W**2
    drag = 44*y*(16*R**3/105)*W**3 + 24*x**2*W**4
    growth = (2+4*y)*W**4 - (M-x)*(drive.pressure(x)-drive.THRESHOLD)*area
    return R, -Z/x, Y/x, (A, B, C, D, beta), (
        drag, (2+2*b*b)*W**4, (2*b*b+4*a*a)*W**4, 2*area, growth)


def _base(values, readouts):
    drag, fluid, solid, slip, growth = values
    s, t, p = wave._vector(readouts, 3, "readouts")
    return (Q(0), drag, fluid, solid, slip, s-growth, t-s, p-t)


def _observables(R, l, h, bits, use):
    """Directed products preserve the two-by-two moment matrix."""
    a, b, c = bits
    W = 16*R/15
    u = v = t = Q(0)
    if use[0]:
        u = (max(W*W, product(R, l, h, a+1)-Q(1, 1 << (a+1))) if l or h else W*W)
    if use[1]:
        v = (product(R, 2*l, 2*h, b+1)+Q(1, 1 << (b+1)) if l or h else W*W)
    if use[2]:
        t = max(W, integral(R, -4, c))
    return u, v, t


def query(R, flow, x, tau, weights, *, readouts=wave.ZERO_READOUT,
          add_work=False):
    """Linear functional at a fixed strength. The moment weights specify
    the work term if requested. Skip unused moments before computing them.
    """
    R, l, h, coeff, base = _parts(R, flow, x)
    A, B, C, D, beta = coeff
    w = wave._vector(weights, 8, "weights")
    if type(add_work) is not bool:
        raise TypeError("add_work must be boolean")
    constant = sum(s*t for s, t in zip(w, _base(base, readouts), strict=True))
    back = (w[0]*A+w[1]*B+(beta if add_work else 0), w[1]*C, (w[1]-w[5])*D)
    factors = tuple(abs(q) if i == 2 or l or h else Q(0) for i, q in enumerate(back))
    j = allocate(factors, tau)
    moments = _observables(R, l, h, j, back)
    return {"value": constant + sum(a*b for a, b in zip(back, moments, strict=True)),
            "error": sum(c/(1 << k) for c, k in zip(factors, j, strict=True)),
            "bits": j, "back": back}


def ledger(R, flow, x, target, readouts=wave.ZERO_READOUT):
    """Numerical integrals and exact rational moment-error propagation."""
    R, l, h, coeff, base = _parts(R, flow, x)
    A, B, C, D, beta = coeff
    readouts = wave._vector(readouts, 3, "readouts")
    target = drive._rational(target)
    active = int(bool(l or h))
    factors = (active*(abs(A)+abs(B)), active*abs(C), 2*abs(D))
    j = allocate(factors, target)
    u, v, t = _observables(R, l, h, j, (True,)*3)
    zero = Q(0)
    diff = (A*u, B*u+C*v+D*t, zero, zero, zero, -D*t, zero, zero)
    values = tuple(a+b for a, b in zip(diff, _base(base, readouts), strict=True))
    du, dv, dt = Q(active, 1 << j[0]), Q(active, 1 << j[1]), Q(1, 1 << j[2])
    loss = (abs(A)*du, abs(B)*du+abs(C)*dv+abs(D)*dt,
            zero, zero, zero, abs(D)*dt, zero, zero)
    net = sum(values)
    return {"values": values, "loss": loss, "bits": j, "factors": factors,
            "uniform_bits": (sum(factors)//target).bit_length(),
            "moments": (u, v, t), "radii": (du, dv, dt), "net": net,
            "net_loss": abs(A+B)*du + abs(C)*dv,
            "work": beta*u, "work_loss": abs(beta)*du,
            "outward": net-readouts[2]+beta*u,
            "outward_loss": abs(A+B+beta)*du+abs(C)*dv}
