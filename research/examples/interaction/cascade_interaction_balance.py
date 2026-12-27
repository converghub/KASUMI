#!/usr/bin/env python3
"""3-D weak-balance regressions using moving faces and laboratory derivatives.

The chart and point-state routines are shared with cascade_fan_check. The
space-time integration, moving endpoints, lateral faces, internal-energy
and entropy sheets are evaluated here without solving for the hidden list.
This is a numerical regression, not an enclosure of quadrature error.
"""
from decimal import Decimal as D, getcontext
from functools import lru_cache
import json
from pathlib import Path

from cascade_fan_check import Tile, J, L, sources, quadrature

getcontext().prec = 85
ZERO, ONE = D(0), D(1)
Y0, Y1 = D("-0.5"), D("1.25")
Z0, Z1 = D("-0.6"), D("1.4")
YQ, ZQ = tuple(quadrature(Y0, Y1, 2)), tuple(quadrature(Z0, Z1, 3))
YF, ZF = ((Y0, -ONE), (Y1, ONE)), ((Z0, -ONE), (Z1, ONE))
KINDS = ("mass", "momentum_x", "momentum_y", "momentum_z", "energy", "internal", "entropy")
TERMS = ("initial", "final", "test_derivative", "bulk", "shock", "end", "side_y", "side_z")
TOL = D("1e-23")
DEST = Path(__file__).resolve().parents[2] / "build" / "InteractionBalance"


def require(condition, detail):
    if not condition:
        raise ArithmeticError(str(detail))


@lru_cache(8192)
def entropy(pi, rho):
    return pi.ln()-2*rho.ln()


def physical(q, t, band):
    """All seven variables, three lab fluxes and regular source in one pass."""
    _, k, _, body = sources(q)
    div = D(2 if band == 3 else 1)/(1+t)
    slip = q[0].v[1]-q[1].v[1]
    records = []
    for i, state in enumerate(q):
        temp = state.temp
        heat = J[i]*k*slip**2/2
        contents = state.conserved() + (state.internal, state.rho*entropy(state.pi, state.rho))
        flux = [state.flux(axis, ZERO) + (state.v[axis]*contents[5], state.v[axis]*contents[6])
                for axis in range(3)]
        forcing = body[i] + (heat-state.pressure*div, heat/temp)
        for m in range(7):
            records.append((contents[m], flux[0][m], flux[1][m], flux[2][m], forcing[m]))
    return records


def cuts(tiles, t, origin, order):
    """Integrate physical volume using chartwise Gauss nodes, no interface smearing."""
    for k, tile in enumerate(tiles):
        offsets = tile.cuts(t)
        center = origin+2+4*k+tile.boost*t
        for r in (-1, 1):
            for band, (lo, hi) in enumerate(zip(offsets, offsets[1:])):
                for u, weight in quadrature(lo, hi, order):
                    yield tile, center+r*u, r*u, r, band, weight


def coefficients(delta):
    """21 independently chosen nonseparable positive quadratic test functions."""
    for j in range(1, 22):
        yield (D(2*j+1)/(43*delta), D(3*j+2)/71, D(4*j+1)/89,
               D(5*j+3)/107, D((j*j+3*j+5) % 23)/19)


def check_case(label, pressures, mach, alpha, order):
    ps = list(map(D, pressures))
    tiles = [Tile(min(ps), max(ps), p, D(mach), D(alpha), D("-0.375"), D("0.2")) for p in ps]
    delta = tiles[0].delta
    origin = D("-1.25")
    start, stop = delta/13, delta*11/12
    tests = tuple(coefficients(delta))
    sums = [[ZERO]*len(TERMS) for _ in tests]
    t0, t1 = start, stop
    for col, t in enumerate((t0, t1)):
        for tile, X, x, r, band, wx in cuts(tiles, t, origin, order):
            for z, wz in ZQ:
                records = physical(tile.states(t, x, z, r, band), t, band)
                for y, wy in YQ:
                    weight = wx*wy*wz*(1 if col == 0 else -1)
                    for row, test, record in zip(sums, tests, records):
                        a, b, c, d, e = test
                        phi = 1+(a*t+b*X+c*y+d*z+e)**2
                        row[col] += weight*phi*record[0]
    for t, wt in quadrature(t0, t1, order):
        for tile, X, x, r, band, wx in cuts(tiles, t, origin, order):
            for z, wz in ZQ:
                records = physical(tile.states(t, x, z, r, band), t, band)
                for y, wy in YQ:
                    weight = wt*wx*wy*wz
                    for row, test, record in zip(sums, tests, records):
                        a, b, c, d, e = test
                        arg = a*t+b*X+c*y+d*z+e
                        u, fx, fy, fz, src = record
                        row[2] += 2*weight*arg*(a*u+b*fx+c*fy+d*fz)
                        row[3] += weight*(1+arg**2)*src
                for y, direction in YF:
                    weight = wt*wx*wz*direction
                    for row, test, record in zip(sums, tests, records):
                        a, b, c, d, e = test
                        phi = 1+(a*t+b*X+c*y+d*z+e)**2
                        row[6] -= weight*phi*record[2]
            for z, direction in ZF:
                records = physical(tile.states(t, x, z, r, band), t, band)
                for y, wy in YQ:
                    weight = wt*wx*wy*direction
                    for row, test, record in zip(sums, tests, records):
                        a, b, c, d, e = test
                        phi = 1+(a*t+b*X+c*y+d*z+e)**2
                        row[7] -= weight*phi*record[3]

        for r, tile, edge in ((-1, tiles[0], origin), (1, tiles[-1], origin+4*len(tiles))):
            X = edge+tile.boost*t
            for z, wz in ZQ:
                records = physical(tile.states(t, D(2*r), z, r, 3), t, 3)
                for y, wy in YQ:
                    weight = wt*wy*wz*r
                    for row, test, record in zip(sums, tests, records):
                        a, b, c, d, e = test
                        phi = 1+(a*t+b*X+c*y+d*z+e)**2
                        row[5] -= weight*phi*(record[1]-tile.boost*record[0])

        for k, tile in enumerate(tiles):
            p = tile.p
            entropy_jump = p.ln()-2*((3*p+1)/(p+3)).ln()
            for r in (-1, 1):
                X = origin+2+4*k+tile.boost*t+r*tile.cuts(t)[1]
                for i in range(3):
                    internal = J[i]*(p+1)/(2*(1+t))-L[i]
                    generated = J[i]*(p-1)/(1+t)*entropy_jump
                    require(generated > 0, "entropy sheet not strictly positive")
                    for m, atom in ((5, internal), (6, generated)):
                        j = 7*i+m
                        a, b, c, d, e = tests[j]
                        for y, wy in YQ:
                            for z, wz in ZQ:
                                phi = 1+(a*t+b*X+c*y+d*z+e)**2
                                sums[j][4] += wt*wy*wz*atom*phi

    rows = []
    for j, values in enumerate(sums):
        i, kind = divmod(j, 7)
        residual = sum(values)
        scale = 1+sum(map(abs, values))
        relative = abs(residual)/scale
        require(relative <= TOL, (label, i, kind, relative, TOL))
        if kind == 6:
            require(values[3] > 0 and values[4] > 0, "entropy production")
            require(residual-values[3]-values[4] < 0, "entropy inequality")
        if kind == 0:
            require(abs(residual-values[7])/scale > 100*TOL, "z-face omission missed")
        if kind >= 5:
            require(abs(residual-values[4])/scale > 100*TOL, "shock omission missed")
        rows.append(dict(phase=i, variable=KINDS[kind], residual=residual, scaled=relative,
                         contributions=dict(zip(TERMS, values))))
    return dict(case=label, orders=[order, order, 2, 3], t=[start, stop], transverse=[Y0, Y1, Z0, Z1],
                pressures=ps, D=tiles[0].boost, alpha=alpha, xi=origin, rows=rows)


def trace_cases():
    """Probe both laboratory and incident Mach on the incoming face."""
    rows = []
    tolerance = D("1e-46")
    for U in map(D, ("1.000000001", "1.5", "9", "10000")):
        p = (4*U**2-1)/3
        for r in (-1, 1):
            alpha = D(r)*D("0.37")
            tile = Tile(p, p+1, p, ZERO, alpha, ZERO, ZERO)
            tile.boost = D(r)
            t = tile.delta*D(3)/5
            x = r*tile.cuts(t)[1]
            for i in range(3):
                for M in map(D, ("0", "1e-12", "1", "10000")):
                    tile.B = ZERO
                    tangential = tile.states(t, x, ZERO, r, 1)[i].v[1]
                    tile.B = -tangential
                    z = (1+t)*M*(2/tile.pre).sqrt()-r*alpha*tile.post*tile.cuts(t)[1]
                    before = tile.states(t, x, z, r, 1)
                    after = tile.states(t, x, z, r, 0)
                    speed = sum(c*c for c in before[i].v).sqrt()
                    mach = speed/(2*before[i].temp).sqrt()
                    incident = [abs(q.v[0]-tile.boost-r*tile.d)/(2*q.temp).sqrt() for q in before]
                    spin = [sum(c*c for c in v.omega)/sum(c*c for c in u.omega)
                            for u, v in zip(before, after)]
                    drag = sources(after)[2]/sources(before)[2]
                    require(min(spin) > 1 and drag > 1, "missing amplification")
                    require(abs(drag-p) <= p*tolerance, ("drag ratio", U, i, r))
                    require(abs(mach-M) <= max(1,M)*tolerance, ("lab Mach", U, i, r, M))
                    error = max(abs(value-U) for value in incident)
                    require(error <= U*tolerance, ("incident Mach", U, i, r, M))
                    rows.append(dict(U=U, phase=i, r=r, M=M, mach=mach, incident=incident,
                                     spin2_ratio=spin, drag_ratio=drag, z=z, B=tile.B))
    return rows


def channels(first, second):
    weight = min(ONE, max(ZERO, abs(second)-D("0.5")))
    value = max(ZERO, first)
    fraction = ((value**2+32*value).sqrt()-value)/16
    return weight*value*fraction, weight*value*(1-fraction)


def sensor_cases():
    """Directly integrate laboratory curl/slip readings through a nonuniform aperture."""
    lo, hi = D(2), D(4)
    tiles = [Tile(lo, hi, p, D("0.7"), D("-0.13"), D("0.125"), ZERO)
             for p in (lo, D("3.1"), hi)]
    points = [(ZERO, D("0.55"), D(8)), (D("0.3"), D("0.15"), D("-0.4")),
              (D("0.71"), D("0.5"), D("1.1")), (ONE, D("1.2"), D("0.125"))]
    w, exact, acquired = ZERO, [ZERO,ZERO], [ZERO,ZERO]
    tol = D("1e-55")
    tested = 0
    min_band = D("Infinity")
    for u, weight, z in points:
        t = u*tiles[0].delta
        w += weight*(tiles[0].delta+t/2)
        for tile, _, x, r, band, dx in cuts(tiles, t, ZERO, 3):
            q = tile.states(t, x, z, r, band)
            spin = q[1].omega[1]
            jump = q[0].v[1]-q[1].v[1]
            split = q[0].omega[2]-q[1].omega[2]
            first = -spin*(1+t)/tile.alpha
            second = 2*jump*split
            if band == 0:
                min_band = min(min_band, abs(second))
                require(abs(second) > 2, "active channel margin")
            else:
                require(second == 0, "inactive channel")
            v = channels(first, second)
            for index in (0, 1):
                exact[index] += weight*dx*v[index]
            radii = (D("1e-8"), D("0.021"), D("0.017"))
            measured = (spin+radii[0], jump-radii[1], split+radii[2])
            observed = channels(-measured[0]*(1+t)/tile.alpha, 2*measured[1]*measured[2])
            for index in (0, 1):
                acquired[index] += weight*dx*observed[index]
            err1 = radii[0]*(1+t)/abs(tile.alpha)
            err2 = 2*(abs(measured[1])*radii[2]+abs(measured[2])*radii[1]+radii[1]*radii[2])
            bill = err1+tile.e*min(ONE, max(ZERO, err2-D("0.5")))
            require(sum(abs(a-b) for a, b in zip(v, observed)) <= bill+tol, "primitive noise bill")
            for perturb in map(D, ("0", "0.5", "0.500000001", "1.25", "2")):
                shifted = channels(first, second+perturb)
                distance = sum(abs(a-b) for a, b in zip(v, shifted))
                limit = tile.e*min(ONE, max(ZERO, perturb-D("0.5")))
                require(distance <= limit+tol, "selector bound")
                if band == 2:
                    require(abs(distance-limit) <= tol, "sharp margin")
                tested += 1
    target = (4*w*sum((tile.p-1)**2/(tile.p+3) for tile in tiles),
              4*w*sum(4*(tile.p-1)/(tile.p+3) for tile in tiles))
    require(max(abs(a-b) for a, b in zip(exact, target)) <= tol, "aperture integration")
    return dict(readings=exact, expected=target, perturbed=acquired, count=tested,
                min_active=min_band, exposure=w, samples=points)


if __name__ == "__main__":
    cases = [("two", ["2", "4"], "0.75", "0.3", 12),
             ("near", ["1.03", "3", "16"], "1e-5", "-0.125", 12),
             ("high", ["129"], "1000", "0.03", 12)]
    DEST.mkdir(parents=True, exist_ok=True)
    runs = []
    for case in cases:
        result = check_case(*case)
        peak = max(row["scaled"] for row in result["rows"])
        print(case[0], len(result["rows"]), "peak scaled residual", f"{peak:.4E}", flush=True)
        runs.append(result)
    traces = trace_cases()
    sensor = sensor_cases()
    print("trace configurations", len(traces), "selector perturbations", sensor["count"])
    values = dict(tolerance=TOL, runs=runs, traces=traces, sensors=sensor)
    (DEST/"weak.json").write_text(json.dumps(values, default=str, indent=2)+"\n")
