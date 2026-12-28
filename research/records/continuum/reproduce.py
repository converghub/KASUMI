"""Rational checks of both reductions, moving fluxes and the scalar estimator.

No time stepping. Time is represented by d=exp(-t). The tangential value
at the shock and the field value B in the shear can be sampled independently.
Run with Python 3.10+ from any directory.
"""
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from math import isqrt

if __package__:
    from .budget import budget, estimate
else:
    from budget import budget, estimate


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def root(x):
    y = Q(isqrt(x.numerator), isqrt(x.denominator))
    check(y*y == x, ("non-square", x))
    return y


def components(v, w):
    check(len(v) == len(w) == 3, "expected three components")
    return zip(v, w)


def dot(v, w):
    return sum(a*b for a, b in components(v, w))


def scale(s, v):
    return tuple(s*a for a in v)


def diff(v, w):
    return tuple(a-b for a, b in components(v, w))


def path(c, d):
    """Differentiate the explicit path before checking the force law."""
    p = max(c-d, Q(0))
    den = 1+p*p
    w = d/den
    rate = -d/den - 2*p*d*d/den**2
    return w, rate


def exchange(v, temp, k, h, rho, acceleration, heating):
    """Check each phase momentum and total energy after zero transport."""
    power, entropy, drag = Q(0), Q(0), Q(0)
    for i in range(3):
        f = [Q(0)]*3
        heat = q = Q(0)
        for j in range(3):
            dv = diff(v[i], v[j])
            f = [a-k[i][j]*b for a, b in components(f, dv)]
            heat += k[i][j]*dot(dv, dv)*Q(1, 2)
            q += h[i][j]*(temp[j]-temp[i])
        work = heat+q+dot(f, v[i])
        check(tuple(f) == scale(rho[i], acceleration[i]), ("momentum", i))
        check(work == rho[i]*(heating[i]+dot(v[i], acceleration[i])), ("energy", i))
        check(temp[i] > 0, ("temperature", i))
        entropy += (heat+q)/temp[i]
        power += work
        drag += heat
    check(power == 0 and entropy > 0 and drag > 0, "mixture")
    return drag


def shear(B, c, d):
    w, r = path(c, d)
    n = (Q(1, 3), Q(2, 3), Q(2, 3))
    rho = (1, 1, 2)
    v = [scale(B+j*w, n) for j in (1, 1, -1)]
    a = [scale(j*r, n) for j in (1, 1, -1)]
    temp = [2+(1-w*w)/2+j*d for j in (1, -1, 0)]
    dt = [-w*r-j*d for j in (1, -1, 0)]
    dv = diff(v[0], v[2])
    s = root(dot(dv, dv))/2
    k = Q(1, 2)+root(abs(s*((temp[0]-temp[1])/2-s)))
    drag = exchange(v, temp, [[k]*3]*3, [[Q(1, 3)]*3]*3, rho, a, dt)
    check(drag == -4*w*r, "shear drag")
    U = sum(rho[i]*temp[i] for i in range(3))
    E = U+sum(rho[i]*dot(v[i], v[i])/2 for i in range(3))
    check(E == 10+2*B*B, "shear total energy")
    return U-8


def gas_flux(state, V, y):
    rho, P, u = state
    v = (V+u, y, Q(0))
    j = rho*u
    return j, j*v[0]+P, j*y, j*v[2], u*(P+rho*dot(v, v)/2)+P*v[0]


def bridge(M, N, y, c, d):
    V = M-N
    b = (N*N+2)/(3*N)
    up = Q(2), Q(1), N
    down = 2*N/b, 1+2*N*(N-b), b
    check(gas_flux(up, V, y) == gas_flux(down, V, y), ("jump", M, N))
    A = down[1]/down[0]
    check(0 < b < N and down[1]/down[0]**2 > up[1]/up[0]**2, "shock entropy")
    # Isentropic compression to the downstream density at gamma=2.
    iso = (up[1]/up[0])*(down[0]/up[0])
    shock, rev = 2*N*(A-iso), 2*N*(iso-Q(1, 2))
    check(shock > 0 and b*down[1]-N == shock+rev, "front heating")
    w, r = path(c, d)
    energy = []
    for rho, P, u in (up, down):
        gas = P/rho
        hot, cold = (A+Q(1, 4)+(1-w*w)/2+j*A*d for j in (1, -1))
        check(0 < cold < gas < hot, "thermal domain")
        v = [(V+u, y, Q(0)), (0, w, 0), (0, -w, 0)]
        dv = diff(v[1], v[2])
        s = root(dot(dv, dv))/2
        k = Q(1, 2)+root(abs(s*((hot-cold)/(2*A)-s)))
        h, j = (hot-cold)/(4*(hot-gas)), (hot-cold)/(4*(gas-cold))
        drag = exchange(v, (gas, hot, cold), ((0, 0, 0), (0, 0, k), (0, k, 0)),
                        ((0, h, j), (h, 0, Q(1, 4)), (j, Q(1, 4), 0)), (rho, 1, 1),
                        ((0, 0, 0), (0, r, 0), (0, -r, 0)), (0, -w*r-A*d, -w*r+A*d))
        check(drag == -2*w*r, "bridge drag")
        energy.append((P+rho*dot(v[0], v[0])/2, hot+w*w/2+Q(1, 10), cold+w*w/2+Q(1, 10)))
    return energy, w, hot+cold-2*A-Q(1, 2)


def check_budget():
    """Check signs, width scaling, guards and cancellation using mock increments."""
    d = Q(26, 27)
    trajectory = (Q(3, 40), Q(7, 100), Q(2, 25))
    run = budget(0, 2, d, reading="0.962", noise="0.0001", increments=trajectory)
    check(run["shock_rate"] == 1 and run["vorticity_gain"] == 2, "shock rate")
    check(run["friction"] == (Q(7436359, 10**8), Q(7474839, 10**8)), "heat interval")
    check(run["space"] == (Q(25161, 10**8), Q(63641, 10**8)), "space interval")
    check((run["time_error"], run["iteration"]) == (Q(-1, 200), Q(1, 100)), "signs")
    for i in range(2):
        for j in range(2):
            check(run["shock"][i]+run["friction"][j]+run["space"][1-j]+run["time_error"]
                  + run["iteration"] == run["net"][i], "joint endpoints")
    cli = subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("budget.py")),
                          "--mach", "0", "--normal", "2", "--d", "26/27",
                          "--increments", "-1/3", "0", "1"], check=True,
                         text=True, capture_output=True)
    check(any(line.split() == ["time_error", "1/3"] for line in cli.stdout.splitlines()),
          "signed command-line fractions")
    base = budget(0, 2, d)
    enlarged = budget(10**6, 2, d, width=3)
    check(enlarged["shock"] == base["shock"] and
          enlarged["friction"] == scale(3, base["friction"]), "width scaling")
    check(base["friction"] == (Q(53, 729), Q(10024, 133225)), "blind bounds")
    check(budget(5, 2, 1)["shock"] == (0, 0), "zero time")
    check(budget(2, 2, Q(26, 27), reading=d, noise=0)["conditional_radius"] == 0,
          "exact slip")
    # t is slightly greater than 1/26 for d=25/26. The first log term
    # alone would accept this invalid input.
    for args in ((-1, 2, d), (0, 1, d), (0, 2, 0), (0, 2, Q(25, 26)),
                 (0, 2, d, 0), (0, 2, d, 1, d), (0, 2, d, 1, d, -1),
                 (0, 2, d, 1, 0, 0), (0, 2, 0.99), (0, 2, "1/0")):
        try:
            budget(*args)
        except ValueError:
            continue
        raise ArithmeticError(("invalid input accepted", args))


def main():
    check_budget()
    for B in (Q(-3), Q(0), Q(10**6)):
        check(shear(B, Q(0), Q(1, 2)) == Q(3, 2), "lower endpoint")
        check(shear(B, Q(1), Q(1, 2)) == Q(42, 25), "upper endpoint")
    traces = extra = sensors = 0
    for M, N, y in product(map(Q, (0, "1/1000000", 1, 10, 10**6)),
                           map(Q, ("1000001/1000000", "3/2", 2, 10, 1000)), map(Q, (0, "-1/2", "1/2", "-5/3", 2))):
        b = (N*N+2)/(3*N)
        duration = 1/(8*(Q(5, 2)+(N*N-b*b)/4))
        d = 1/(1+duration)
        baseline, hi, low_heat = bridge(M, N, y, Q(0), d)
        _, lo, high_heat = bridge(M, N, y, Q(1), d)
        check(high_heat > low_heat, "strict separation")
        for c in (Q(0), d, (1+d)/2, Q(1)):
            history, w, truth = bridge(M, N, y, c, d)
            check(history == baseline and truth == 1-w*w, "observations")
            if abs(y) <= Q(1, 2):
                # At this t < 1/20, some z realizes sin(z) = y + sin(t).
                traces += 1
            else:
                # An independent check of the jump algebra outside this wave.
                extra += 1
            for eps in (Q(0), Q(1, 10000), (hi-lo)/2, Q(1)):
                for measured in (w-eps, w, w+eps):
                    prediction, local, risk = estimate(d, eps, measured)
                    check(abs(prediction-truth) <= local <= risk, "sensor bound")
                    sensors += 1
                check(estimate(d, eps, hi-eps)[1] == risk, "sharpness")
        if (M, N, y) == (0, 2, 0):
            blind = (high_heat-low_heat)/2
            noisy = estimate(d, Q(1, 10000), hi)[2]
            check((low_heat, high_heat, blind, noisy) ==
                  (Q(53, 729), Q(10024, 133225), Q(246571, 194242050),
                   Q(259973, 1350000000)), "example_two")
            print(f"N=2  d={d}  heat=[{low_heat}, {high_heat}]")
            print(f"radii  no slip reading={blind}  noise=1/10000 -> {noisy}")
    check((traces, extra, sensors) == (300, 200, 6000), "missing sampling cases")
    print(f"OK  shear=6  shock traces={traces}  additional flux cases={extra}  readings={sensors}")


if __name__ == "__main__":
    main()
