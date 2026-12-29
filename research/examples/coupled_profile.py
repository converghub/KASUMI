"""WP 24. Construct the reflected sheared shock and solve the probe experiment.

Gamma is two. Geometry and units follow Sections 5 and 5.1. The optional
exchange record specifies a point and a link power per volume at time zero.
All inputs are rational. The profile and its derivative are evaluated exactly.
The known drag integral is displayed symbolically with a rational enclosure.
"""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

if __package__:
    from .coupled import keys, number, parse, require
else:
    from coupled import keys, number, parse, require


MID = Q(1, 2)


def product_and_slope(x, roots):
    """Differentiate a product even at a root, without logarithmic derivatives."""
    value, slope = Q(1), Q(0)
    for root in roots:
        value, slope = (x-root)*value, value+(x-root)*slope
    return value, slope


def sound(y, roots, scale, eta):
    """Return a and da/dy in Mirror.antisymmetric."""
    def perturb(x):
        p, dp = product_and_slope(x, roots)
        b, db = scale*p, scale*dp
        return b/(1+b*b), db*(1-b*b)/(1+b*b)**2

    f, df = perturb(y)
    g, dg = perturb(1-y)
    return 1+eta*(f-g)/2, eta*(df+dg)/2


def drag_interval():
    # Alternating series for exp(-2), decreasing term magnitudes after n=1.
    term = value = Q(1)
    for n in range(1, 33):
        term = term * Q(-2, n)
        value += term
    return [2*(1-value), 2*(1-value-term*Q(-2, 33))]


def probe(data):
    b = number(data["viscosity_sum"])
    bounds = data["fluid_range"]
    require(type(bounds) is list and len(bounds) == 2, "expected two viscosity endpoints")
    left, right = map(number, bounds)
    require(0 < left <= right < b, "require 0 < lower <= upper < viscosity sum")
    risk = right-left
    sample = data.get("probe")
    if "probe" in data:
        keys(sample, ("time", "reading", "error"))
        t, y, d = (number(sample[k]) for k in ("time", "reading", "error"))
        require(0 < t <= 1 and d >= 0, "use a time in (0,1] and nonnegative probe error")
        risk = min(risk, 2*d/t)
        left = max(left, (y-d-1)/t)
        right = min(right, (y+d-1)/t)
        require(left <= right, "temperature incompatible with viscosity interval")
    return b, left, right, risk


def network(record, sound_at, ratio, pressure):
    """At t=0 prescribe a positive transfer from solid to the first relaxing phase.

    Choose equal entries in the added matrix. All temperatures are then rational,
    including 1 - exp(-2t)/2. Report the full matrix of added signed transfers.
    The compensation is an imposed flux. It need not satisfy Fourier's law.
    """
    keys(record, ("x1", "x2", "x3", "solid_to_cold"))
    x, y, z, q = (number(record[k]) for k in ("x1", "x2", "x3", "solid_to_cold"))
    require(0 < abs(x) <= 1 and 0 <= y <= 1 and 0 <= z <= 1,
            "exchange point outside the column or on the seam")
    require(q > 0, "expected a positive solid-to-cold transfer")
    a = sound_at(y)
    theta = {"gas": a*a*(MID if x < 0 else pressure/ratio),
             "layer": 2-x*x/2-max(x, 0),
             "cold": MID, "partner": MID, "fluid": Q(1), "solid": Q(1)}
    strength = q/(x*x*(theta["solid"]-theta["cold"]))
    transfer = {i: {j: strength*x*x*(ti-tj) for j, tj in theta.items()}
                for i, ti in theta.items()}
    net = {i: sum(row.values()) for i, row in transfer.items()}
    require(transfer["solid"]["cold"] == q, "transfer mismatch")
    require(sum(net.values()) == 0, "unbalanced energy transfer")
    require(all(any(row.values()) for row in transfer.values()), "inactive phase")

    def strings(values):
        return {k: str(x) for k, x in values.items()}

    return {"time": "0", "added_matrix_entry": str(strength),
            "temperature": strings(theta),
            "outgoing": {i: strings(row) for i, row in transfer.items()},
            "source_change": strings({i: -v for i, v in net.items()}),
            "q3_change": strings({i: -z*v for i, v in net.items()})}


def experiment(data):
    fields = {"normal_mach", "omega_mid", "heat_tolerance", "stations", "query",
              "viscosity_sum", "fluid_range"}
    require(type(data) is dict, "expected an object")
    keys(data, fields | ({"probe", "exchange"} & data.keys()))
    m, omega, eps = (number(data[k]) for k in ("normal_mach", "omega_mid", "heat_tolerance"))
    require(m > 1 and eps > 0, "normal Mach must exceed one and tolerance must be positive")

    def points(k):
        require(type(data[k]) is list, f"expected a list of {k} positions")
        result = list(map(number, data[k]))
        require(all(0 <= x <= 1 for x in result), f"positions in {k} must lie in [0,1]")
        return result

    stations = set(points("stations")) | {MID}
    roots = sorted(stations | {1-x for x in stations})
    ratio = 3*m*m/(m*m+2)
    pressure = MID+2*(m*m-1)/3
    heat = m*(pressure/ratio-MID*ratio)
    require(heat > 0, "a compressive shock must heat")
    eta = min(Q(1), eps/heat)
    _, slope = product_and_slope(MID, roots)
    scale = -omega/(m*eta*slope)
    # |b/(1+b^2)| <= 1/2 bounds the entire reflected perturbation.
    cap = heat*eta/2
    b, left, right, risk = probe(data)

    def row(y):
        a, da = sound(y, roots, scale, eta)
        require(a > 0 and abs(heat*a-heat) <= cap, "profile outside enclosure")
        require(a+sound(1-y, roots, scale, eta)[0] == 2, "reflection mismatch")
        return {"y": str(y), "sound": str(a), "shock_flux": str(heat*a),
                "curl_up": str(-m*da), "curl_down": str(-m*da/ratio)}

    require(all(sound(x, roots, scale, eta)[0] == 1 for x in stations), "station mismatch")
    require(-m*sound(MID, roots, scale, eta)[1] == omega, "central curl mismatch")

    def amounts(u):
        return {"shock": str(heat), "drag": "2*(1-exp(-2))", "fluid": str(2*(1+u)),
                "solid": str(2*(b-u)), "slip": "1"}

    result = {
        "scope": "WP 24 sections 5-7. Stationary plane, gamma=2. Optional thermal network at t=0.",
        "profile": {"roots": list(map(str, roots)), "scale": str(scale), "eta": str(eta),
                    "station_flux": str(heat), "omega_mid": str(omega),
                    "uniform_heat_difference_at_most": str(cap)},
        "evaluations": [row(y) for y in points("query")],
        "probe": {"compatible_u": [str(left), str(right)], "lower_u_heats": amounts(left),
                  "upper_u_heats": amounts(right), "estimate": amounts((left+right)/2),
                  "radius_this_reading": str(right-left), "radius_worst_reading": str(risk)},
        "drag_enclosure": list(map(str, drag_interval())),
    }
    if "exchange" in data:
        result["exchange"] = network(data["exchange"], lambda y: sound(y, roots, scale, eta)[0],
                                     ratio, pressure)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(experiment(parse(args.input.read_text(encoding="utf-8"))),
                         indent=2, sort_keys=True))
    except (ValueError, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
