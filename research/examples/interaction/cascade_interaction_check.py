#!/usr/bin/env python3
"""Independent regression checks for cascade_interaction.py (stdlib only)."""
from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random
import subprocess
import sys

from cascade_interaction import EXAMPLE, BLIND_EXAMPLE, KEYS, Surd, log_bounds, report, scan

getcontext().prec = 120
rng = Random(4271003)
checks = Counter()
TOL = D("1e-85")


def require(key, ok):
    if not ok:
        raise ArithmeticError(key)
    checks[key] += 1


def dec(x):
    if isinstance(x, Surd):
        return dec(x.a) + dec(x.b)*dec(x.d).sqrt()
    if isinstance(x, Q):
        return D(x.numerator)/x.denominator
    return D(x)


def decode(value):
    if isinstance(value, dict):
        return Surd(Q(value["a"]), Q(value["b"]), Q(value["d"]))
    return Surd(Q(value))


def intervals(raw):
    return [(decode(a), decode(b)) for a, b in raw]


def contains(raw, x):
    return any(a <= x <= b for a, b in intervals(raw))


def compare(key, x, y):
    require(key, abs(dec(x)-dec(y)) <= TOL*max(1, abs(dec(x)), abs(dec(y))))


def exact_arithmetic():
    require("equal roots", Surd(7, 3, 2) == Surd(7, 1, 18))
    require("tiny root gap", Surd(Q(1, 10**500), 3, 2) > Surd(0, 1, 18))
    require("negative root gap", Surd(-1, -3, 2) < Surd(-1, -1, Q(1799, 100)))
    require("rational root", Surd(5, 4, Q(9, 16)) == 8)
    for _ in range(700):
        def z():
            return Q(rng.randint(-100, 100), rng.randint(1, 31))
        a, b = z(), z()
        f, g = Surd(a, b, abs(z())), Surd(z(), z(), abs(z()))
        require("comparison", (f < g) == (dec(f) < dec(g)))
        require("antisymmetry", f.compare(g) == -g.compare(f))
        if f != 0:
            require("division", (f*f)/f == f)
        zone = f.bounds(24)
        require("root enclosure", dec(zone.lo)-TOL <= dec(f) <= dec(zone.hi)+TOL)
        require("root width", zone.hi-zone.lo <= Q(1, 10**24))
        t = Q(rng.randint(0, 999), 32000)
        log = log_bounds(t, 27)
        require("log enclosure", dec(log.lo)-TOL <= (1+dec(t)).ln() <= dec(log.hi)+TOL)
        require("log width", log.hi-log.lo <= Q(1, 10**27))


def direct_fit(n, lo, hi, x, y, e, d):
    """Independent fixed-d decision using the two L1 breakpoints and bounds."""
    if d < n*(lo-1) or d > n*(hi-1):
        return False
    q = d/n
    low = n*q**2/(4+q)
    k = 0 if hi == lo else min(n-1, (d-n*(lo-1))//(hi-lo))
    packed = k*[hi] + (n-1-k)*[lo]
    packed.append(n+d-sum(packed))
    high = sum((p-1)**2/(p+3) for p in packed)
    probes = [low, high, max(low, min(high, x)), max(low, min(high, d-y))]
    return min(abs(x-u)+abs(y-(d-u)) for u in probes) <= e


def scan_cases():
    for _ in range(320):
        n = rng.randint(1, 7)
        lo = Q(rng.randint(7, 14), 6)
        hi = lo + Q(rng.randrange(22), 5)
        x, y, e = (Q(rng.randint(-30, 91)*n, 29), Q(rng.randint(-25, 90)*n, 31),
                   Q(rng.randint(0, 128)*n, 47))
        rows = list(scan(n, lo, hi, x, y, e))
        require("window count", len(rows) <= 2*n)
        for j in range(-1, 44):
            d = n*(lo-1) + n*(hi-lo)*Q(j, 42)
            fit = direct_fit(n, lo, hi, x, y, e, d)
            require("fixed sum", fit == any(a <= d <= b for (a, b), _ in rows))
        for (a, b), points in rows:
            require("points count", a <= b and len(points) == 4)
            for u, v, d in points:
                require("endpoint", d == a or d == b)
                require("projection", u+v == d and abs(u-x)+abs(v-y) <= e)
                require("excess", n*(lo-1) <= d <= n*(hi-1))
                require("mean", d*d <= u*(d+4*n))
                require("corner prior", 0 <= u and 0 <= v)


def data_for(pressures, lo, hi, alpha, shifts, steps, method, samples, eps, eta, dx, dy):
    delta = (lo-1)/(16*(3*lo+1))
    w = sum(weight*(delta+Q(u)/2) for u, weight in samples)
    a = 4*w*sum((p-1)**2/(p+3) for p in pressures)
    c = 4*w*sum(4*(p-1)/(p+3) for p in pressures)
    return dict(count=len(pressures), lo=lo, hi=hi, exposure=samples,
                alpha=alpha, shifts=shifts, steps=steps, method=method,
                epsilon=eps, eta=eta, A=a+dx, C=c+dy)


def reference(pressures, d):
    """Evaluate the true six outputs independently by high-precision log and
    an explicit Picard recurrence for the trial temperature at each step."""
    n = len(pressures)
    lo, hi, alpha, shifts = (Q(d[key]) for key in ("lo", "hi", "alpha", "shifts"))
    delta = (lo-1)/(16*(3*lo+1))
    m = 3*(hi+1)
    reserve = 26 + 8*hi*(hi+3)/(lo-1)**2
    cold = (2 + 4*delta + m/2 + Q(1, 6) + alpha*alpha*m**3/6)/(m+1)
    mean = cold + (m*reserve+1)/(4*(m+1)) + Q(1, 24)
    multiplier = 8*n*(m+1)
    t, implicit, trial = Q(0), mean, mean
    for h in d["steps"]:
        t += h
        beta = h/(1+t)
        implicit /= 1+beta
        if d["method"] is None:
            trial /= 1+beta
        else:
            previous = trial
            for _ in range(d["method"]):
                trial = previous-beta*trial
    shadow = mean/(1+t)
    shock = sum(4*t*(p-1)**2/(p+3) for p in pressures)
    log = (1+dec(t)).ln()
    drag = sum(dec(4*t*(p+7)) + dec(8*(delta*(p+3)-(p-1)/2))*log for p in pressures)
    gain = 4*t*sum(p+3+shifts for p in pressures)
    work = dec(gain-shock)-drag
    space = multiplier*(shadow-mean) - 4*t*sum(p+3 for p in pressures)
    time, iterate = multiplier*(implicit-shadow), multiplier*(trial-implicit)
    return (work, shock, drag, space, time, iterate), space+time+iterate, gain+space+time+iterate


def evaluate(data, pressures, result):
    require("feasible", result["consistent"])
    t = sum(data["steps"], Q(0))
    n = len(pressures)
    d = sum(p-1 for p in pressures)
    require("projection supports truth", contains(result["pressureExcess"], d))
    actual, signed, computed = reference(pressures, data)
    require("exact gain", computed == result["computed"])
    require("signed support", contains(result["signedIntervals"], signed))
    require("sharp magnitude", abs(signed) <= decode(result["absoluteMaximum"]))
    require("cooling", signed < -16*t*n if t else signed == 0)
    values = result["estimates"]
    require("signed budget", computed == sum(values.values()))
    require("sign arithmetic", sum(values[k] for k in KEYS[3:]) == result["signedEstimate"])
    require("signed certificate", abs(signed-result["signedEstimate"]) <= result["jointUpper"])
    require("time exact", actual[4] == values["time"])
    require("iterate exact", actual[5] == values["iterate"])
    for key, truth in zip(KEYS, actual):
        err = abs(dec(values[key])-dec(truth))
        require("certificate "+key, err <= dec(result["jointUpper"])+TOL)
    lo, hi = map(Q, result["minimaxRadiusEnclosure"])
    require("cap order", 0 <= lo <= hi <= result["dataCap"] <= result["uniformCap"])
    require("allowance", hi+result["roundingAllowance"] == result["jointUpper"])
    require("complexity", 0 < result["candidates"] <= (12 if isinstance(data["exposure"], dict) else 8)*n)
    bounds = intervals(result["signedIntervals"])
    sharp = (dec(bounds[-1][1])-dec(bounds[0][0]))/2
    require("conditional radius", dec(lo)-TOL <= sharp <= dec(hi)+TOL)
    compare("sharp endpoint", max(abs(dec(bounds[0][0])), abs(dec(bounds[-1][1]))),
            decode(result["absoluteMaximum"]))


def randomized():
    for _ in range(240):
        n = rng.randint(1, 10)
        lo = Q(rng.randint(16, 43), 15)
        hi = lo+Q(rng.randint(0, 25), 9)
        delta = (lo-1)/(16*(3*lo+1))
        steps = [delta*Q(rng.randrange(11), 50) for _ in range(rng.randint(0, 5))]
        alpha = Q(rng.choice([-1, 1])*rng.randint(1, 40), 13)
        shifts = Q(rng.randint(0, 25), 7)
        pressures = [lo+(hi-lo)*Q(rng.randint(0, 6), 6) for _ in range(n)]
        samples = [[delta*Q(rng.randrange(11), 10), Q(rng.randint(1, 7), 5)]
                   for _ in range(rng.randint(1, 4))]
        eps = rng.choice([Q(0), delta*rng.randint(1, 5)])
        eta = rng.choice([Q(0), delta*Q(rng.randint(1, 24), 11)])
        method = rng.choice([None, 0, 1, 2, 5])
        dx, dy = Q(rng.randint(-4, 4), 8)*(eps+eta), Q(rng.randint(-4, 4), 8)*(eps+eta)
        d = data_for(pressures, lo, hi, alpha, shifts, steps, method, samples, eps, eta, dx, dy)
        r = report(d)
        evaluate(d, pressures, r)
        same = dict(d, exposure=r["exposure"], epsilon=eps+eta, eta=0)
        require("aperture and noise split invariance", report(same) == r)
        if not eps and not eta:
            require("zero budget radius", r["minimaxRadiusEnclosure"] == ["0", "0"])
        if hi == lo:
            require("degenerate prior", r["minimaxRadiusEnclosure"] == ["0", "0"])


def exhaustive():
    grid = [Q(2)+Q(i, 2) for i in range(5)]
    delta = Q(1, 112)
    table = []
    for n in range(1, 5):
        for eps in (Q(0), delta/3, 2*delta, 60*delta):
            base = data_for([Q(3)]*n, Q(2), Q(4), Q(-3, 7), Q(4, 9), [delta/2], 2,
                            [[0, 1]], eps, Q(0), Q(0), Q(0))
            r = report(base)
            require("worst case", r["minimaxRadiusEnclosure"] == [str(r["uniformCap"])]*2)
            for points in product(grid, repeat=n):
                a = 4*delta*sum((p-1)**2/(p+3) for p in points)
                c = 4*delta*sum(4*(p-1)/(p+3) for p in points)
                if abs(base["A"]-a)+abs(base["C"]-c) <= eps:
                    evaluate(base, points, r)
                if n == 1:
                    require("single pressure decision", contains(r["pressureExcess"], points[0]-1)
                            == (abs(base["A"]-a)+abs(base["C"]-c) <= eps))
            table.append((n, eps, r["uniformCap"]))
    require("worst case matrix", len(table) == 16)


def edge_cases():
    r = report(EXAMPLE)
    require("disconnected set", r["pressureExcess"] == [["1", "1"], ["12/5", "3"]])
    require("hole", not contains(r["pressureExcess"], 2))
    require("two signed components", len(r["signedIntervals"]) == 2)
    require("exact counterexample sharp radius", r["minimaxRadiusEnclosure"] == ["1/28"]*2)
    require("incompatible", report(dict(EXAMPLE, A=20))["consistent"] is False)
    zero = report(dict(EXAMPLE, steps=[]))
    require("zero schedule", zero["jointUpper"] == 0 and zero["signedIntervals"] == [["0", "0"]])
    tiny = Q(1, 10**90)
    for eps in (Q(0), tiny):
        q = dict(EXAMPLE, A=Q(1, 140)+tiny, C=Q(1, 35), epsilon=eps)
        r = report(q)
        require("no tolerance on membership", r["consistent"] == (eps == tiny))
    for bad in (dict(lo=1), dict(hi=1), dict(alpha=0), dict(shifts=-1),
                dict(exposure=[]), dict(exposure=0), dict(exposure=[[1, 1]]),
                dict(exposure=[[0, -1]]), dict(exposure=[[0]]), dict(eta=-1),
                dict(epsilon=-1), dict(count=0), dict(count=True), dict(method=-1),
                dict(method=False), dict(steps=[-1, 1]), dict(steps=[1]), dict(A=0.1)):
        try:
            report(dict(EXAMPLE, **bad))
        except ValueError:
            checks["invalid input"] += 1
        else:
            raise ArithmeticError(f"accepted invalid input {bad}")
    path = Path(__file__).with_name("cascade_interaction.py")
    cli = subprocess.run([sys.executable, "-B", path], input=json.dumps(EXAMPLE), text=True,
                         stdout=subprocess.PIPE, check=True)
    require("stdin", json.loads(cli.stdout) == json.loads(json.dumps(report(EXAMPLE), default=str)))


def raw_fit_bounds(d, low, high, x, y, e, gain):
    """Independent linear constraints in inverse gain for a fixed row.

    Each of the four sign pairs expands one supporting half-plane of L1.
    The lower and upper restrictions on the share have opposite slopes.
    Intersect the scaled sum restrictions and the two restrictions for
    intersecting [low,high]. This method uses no quadratic roots.
    """
    l, h = gain
    for p, q in product((-1, 1), repeat=2):
        a = p*x + q*y - e
        u = low if q >= p else high
        b = q*d - (q-p)*u
        if a > 0:
            h = min(h, b/a)
        elif a < 0:
            l = max(l, b/a)
        elif b < 0:
            return False
    return l <= h


def unknown_rows():
    for _ in range(380):
        n, lo = rng.randint(1, 9), Q(rng.randint(9, 14), 8)
        hi = lo + Q(rng.randrange(23), 3)
        low = Q(rng.randint(1, 19), 15)
        high = low + Q(rng.randint(0, 19), 9)
        gain = low, high
        x = Q(rng.randint(0, 54)*n, 17)
        y = Q(rng.randint(0, 68)*n, 31)
        e = Q(rng.randint(0, 160)*n, 47) if rng.randrange(4) else Q(0)
        rows = list(scan(n, lo, hi, x, y, e, gain))
        require("unknown window count", len(rows) <= 3*n)
        for j in range(41):
            d = n*(lo-1)+n*(hi-lo)*Q(j, 40)
            k = 0 if hi == lo else min(n-1, (d-n*(lo-1))//(hi-lo))
            packed = k*[hi]+(n-1-k)*[lo]
            packed.append(n+d-sum(packed))
            mn = d*d/(d+4*n)
            mx = sum((p-1)**2/(p+3) for p in packed)
            fit = raw_fit_bounds(d, mn, mx, x, y, e, gain)
            require("unknown fixed sum", fit == any(a <= d <= b for (a, b), _ in rows))
        for (a, b), points in rows:
            for u, v, d in points:
                require("unknown point feasible", raw_fit_bounds(d, u, u, x, y, e, gain))
                require("unknown endpoint", d == a or d == b)
                require("unknown positive candidate", u > 0 and v > 0 and u+v == d)


def unknown_cases():
    exact = report(BLIND_EXAMPLE)
    require("two pressure radius", exact["minimaxRadiusEnclosure"] == ["1/77", "1/77"])
    require("two pressure gap", exact["pressureExcess"] == [["4", "4"], ["45/11", "52/11"]])
    require("known full exposure", report(dict(BLIND_EXAMPLE, exposure="1/112"))[
        "minimaxRadiusEnclosure"] == ["0", "0"])
    for pressures in ([Q(2), Q(4)], [Q(37, 11)]*2):
        parsed = dict(BLIND_EXAMPLE, steps=list(map(Q, BLIND_EXAMPLE['steps'])))
        evaluate(parsed, pressures, exact)
    for _ in range(180):
        n = rng.randint(1, 9)
        lo = Q(rng.randint(19, 39), 17)
        hi = lo + Q(rng.randint(0, 22), 3)
        delta = (lo-1)/(16*(3*lo+1))
        pressures = [lo+(hi-lo)*Q(rng.randint(0, 30), 30) for _ in range(n)]
        samples = [[delta*Q(rng.randint(0, 19), 19), Q(rng.randint(1, 7), 10)]]
        eps = rng.choice([Q(0), delta*rng.randint(1, 4)])
        eta = rng.choice([Q(0), delta*Q(rng.randint(1, 12), 7)])
        method = rng.choice([None, 0, 1, 4])
        dx = Q(rng.randrange(5), 8)*(eps+eta)
        dy = Q(rng.randrange(5), 8)*(eps+eta)
        data = data_for(pressures, lo, hi, Q(-2, 11), Q(1, 4), [delta/2, delta/3],
                        method, samples, eps, eta, dx, dy)
        known = report(data)
        w = known["exposure"]
        exact_gain = report(dict(data, exposure=dict(min=w, max=w)))
        require("point gain support", intervals(known["pressureExcess"]) ==
                intervals(exact_gain["pressureExcess"]))
        require("point gain radius", known["minimaxRadiusEnclosure"] ==
                exact_gain["minimaxRadiusEnclosure"])
        blind = dict(data, exposure=dict(min=w/3, max=2*w))
        r = report(blind)
        evaluate(blind, pressures, r)
        require("information order", Q(known["minimaxRadiusEnclosure"][0]) <=
                Q(r["minimaxRadiusEnclosure"][1]))
    for q in (Q(2), Q(7, 3), Q(381, 125), Q(4)):
        data = data_for([q], Q(2), Q(4), Q(1), Q(0), [Q(1, 112)], 1, [[Q(1, 112), 1]],
                        Q(0), Q(0), Q(0), Q(0))
        saved = report(dict(data, exposure=dict(min=Q(1, 10**8), max=10**8)))
        require("single inversion", saved["pressureExcess"] == [[str(q-1), str(q-1)]])
        require("single unknown radius", saved["minimaxRadiusEnclosure"] == ["0", "0"])
    for raw in (dict(min=0, max=1), dict(min=2, max=1), dict(min=2)):
        try:
            report(dict(BLIND_EXAMPLE, exposure=raw))
        except ValueError:
            checks["invalid calibration"] += 1
        else:
            raise ArithmeticError("bad calibration accepted")
    require("dark second channel", not report(dict(BLIND_EXAMPLE, C=0))["consistent"])
    require("dark input", not report(dict(BLIND_EXAMPLE, A=0, C=0))["consistent"])


def calibration_jump():
    threshold = Q(45, 44)
    for gain in sorted({Q(1), threshold, Q(13, 11), threshold - Q(1, 10**80),
                        threshold + Q(1, 10**80)} | {Q(1) + Q(k, 704) for k in range(129)}):
        data = dict(BLIND_EXAMPLE, exposure=dict(min=Q(1, 112)/gain, max=Q(1, 112)))
        decision = report(data)
        radius = (gain-1)/14 if gain >= threshold else Q(0)
        support = [["4", "4"]]
        if gain >= threshold:
            support.append(["45/11", str(4*gain)])
        require("calibration gap", decision["pressureExcess"] == support)
        require("calibration jump", decision["minimaxRadiusEnclosure"] == 2*[str(radius)])
        require("calibration disconnected", len(decision["signedIntervals"]) == len(support))
        if gain == threshold:
            require("threshold singleton", all(a == b for a, b in decision["signedIntervals"]))
            require("threshold value", radius == Q(1, 616))


def endpoint_calibrations():
    """Closed formula for any pair of pressure endpoints and arbitrary gain ceiling."""
    priors = [(Q(1), Q(3)), (Q(1), Q(1)), (Q(1, 10**5), Q(16)), (Q(1, 3), Q(4, 5))]
    for _ in range(120):
        low = Q(rng.randint(1, 33), rng.randint(1, 27))
        priors.append((low, low+Q(rng.randint(0, 165), rng.randint(1, 20))))
    for low, high in priors:
        delta = low/(16*(3*low+4))
        base = low+high
        divider = low*high + 2*base
        start = high + 2*high*(high-low)/divider
        end = base + 2*(high-low)**2/divider
        critical = start/base
        require("end classification", (critical > 1) == (low*divider < 2*high*(high-low)))
        require("end order", start < end <= 2*high and base <= end)
        q = low**2/(low+4)+high**2/(high+4)
        data = dict(BLIND_EXAMPLE, lo=low+1, hi=high+1, steps=[delta],
                    A=4*delta*q, C=4*delta*(base-q))
        for g in sorted({Q(1), max(Q(1), critical-Q(1, 10**47)), max(Q(1), critical),
                         max(Q(1), critical+Q(1, 10**47)), end/base, (base+end)/(2*base),
                         Q(100)}):
            bound = min(end, g*base)
            ceiling = base if g < critical else bound
            radius = 2*delta*(ceiling-base)
            want = [[str(base), str(ceiling)]]
            if 1 < critical <= g:
                want = [[str(base), str(base)], [str(start), str(ceiling)]]
            actual = report(dict(data, exposure=dict(min=delta/g, max=delta)))
            require("end maximum", actual["minimaxRadiusEnclosure"] == 2*[str(radius)])
            require("end exact union", actual["pressureExcess"] == want)
            require("end signed union", len(actual["signedIntervals"]) == len(want))


if __name__ == "__main__":
    exact_arithmetic()
    scan_cases()
    exhaustive()
    randomized()
    edge_cases()
    unknown_rows()
    unknown_cases()
    calibration_jump()
    endpoint_calibrations()
    print(json.dumps(dict(total=sum(checks.values()), groups=checks), sort_keys=True, indent=2))
