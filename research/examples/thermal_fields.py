"""Export the two analytic WP22 flows as CSV for numerical comparisons.

Generate the JSON with thermal.py, thermal_fit.py, or the offline demo.
The two endpoints of the certificate are named high and low by *target*
heat. Their order can reverse at another time. Values here use binary64.
All constituents use density 1, gamma 7/5, unit heat capacity and zero
pressure and energy offsets. Only x3 (height) affects the spatial fields.
"""
import argparse
import csv
from fractions import Fraction
from math import cos, fsum, isfinite, log, sin, sqrt
from pathlib import Path
import sys

import replay_thermal
import thermal


GAMMA = 1.4
SOUND = sqrt(GAMMA * ((GAMMA - 1) * 2))


def pair(data):
    replay_thermal.check_fields(data)
    if data.get("status") == "infeasible":
        raise ValueError("incompatible readings have no pair of flows")
    if "status" in data:
        p, q = data["upper"]["p"], data["lower"]["p"]
    else:
        p, q = data["p"], data["q"]
    return list(map(Fraction, p)), list(map(Fraction, q))


def blocks(p, q):
    """Four signs per ordered pair. The coefficients do not depend on p,q."""
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            amplitude = sqrt(float(u*v/2))
            for s, t in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                yield i, j, s, t, amplitude


def snapshot(p, q, high, x, mach, height):
    """x = exp(-time). Compute all fluxes in linear work in the vertex count."""
    if not (0 < x <= 1 and 0 <= mach <= 1e6 and isfinite(height)):
        raise ValueError("expect 0 < exp(-time) <= 1, Mach in [0,1e6], finite height")
    spectrum = p if high else q
    cumulative = float(thermal.dot(spectrum, thermal.response(x, len(spectrum))))
    graph = list(blocks(p, q))
    n = len(graph) + 1
    # Tracer is vertex zero. Other vertices use local bits 2 and 1.
    slip = [0.0]
    slopes = [0.0]
    for i, j, s, t, amplitude in graph:
        rate = ((i if high else j) + 1)/2
        slip.append((s if high else t) * amplitude * float(x)**rate)
        slopes.append(-rate * slip[-1])
    squares = [w*w for w in slip]
    temperatures = [2 - sq/2 for sq in squares]
    mean_v, mean_sq = fsum(slip)/n, fsum(squares)/n
    mean_temp = fsum(temperatures)/n
    u = mach*SOUND + sin(height)
    mu = 0.5  # minimum of {1} and the rate catalogue
    for vertex, v in enumerate(slip):
        temp = temperatures[vertex]
        # Complete background graph with edge weight mu/n. The variance
        # expansion avoids forming the dense n-by-n coefficient array.
        force = mu * (v-mean_v)
        exchange = mu * (temp-mean_temp)
        heat = mu/2 * (v*v - 2*v*mean_v + mean_sq)
        if vertex:
            block = vertex-1
            i, j, s, t, _ = graph[block]
            for bit, mode in ((2, i), (1, j)):
                other = 1 + (block ^ bit)
                extra = ((mode+1)/2 - mu)/2
                force += extra*(v-slip[other])
                exchange += extra*(temp-temperatures[other])
                heat += extra/2*(v-slip[other])**2
        else:
            i = j = -1
            s = t = 0
        yield dict(endpoint="high" if high else "low", exp_neg_t=str(x), time=0.0 if x == 1 else -log(float(x)),
                   x3=height, tracer_mach=mach, vertex=vertex, i=i, j=j, sign_i=s, sign_j=t,
                   density=1, vx=u, vy=v, vz=0, curl_y=cos(height),
                   temperature=temp, pressure=(GAMMA-1)*temp,
                   total_energy=temp+(u*u+v*v)/2, drag_y=force, heat_rate=heat,
                   cumulative_mixture_heat=cumulative, exchange_out=exchange, entropy_source=(heat-exchange)/temp,
                   momentum_residual_y=slopes[vertex]+force,
                   energy_residual=exchange+v*force-heat)


def rows(data, mach, heights, at=None):
    p, q = pair(data)
    coords = at if at is not None else ["1", *data["samples"], data["target"]]
    nodes = sorted({thermal.rational(x) for x in coords}, reverse=True)
    if not (nodes and 0 < nodes[-1] <= nodes[0] <= 1):
        raise ValueError("exp(-time) coordinates must be in (0,1]")
    if not heights or not all(map(isfinite, heights)):
        raise ValueError("supply at least one finite height")
    for x in nodes:
        for height in heights:
            for high in (True, False):
                yield from snapshot(p, q, high, x, mach, height)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--mach", type=float, default=1.0)
    parser.add_argument("--heights", nargs="+", type=float, default=[0.0])
    parser.add_argument("--at", nargs="+", help="rational exp(-time) coordinates")
    args = parser.parse_args()
    try:
        data = replay_thermal.parse(args.certificate.read_text())
        stream = rows(data, args.mach, args.heights, args.at)
        first = next(stream)
        writer = csv.DictWriter(sys.stdout, fieldnames=list(first), lineterminator="\n")
        writer.writeheader()
        writer.writerow(first)
        writer.writerows(stream)
    except (ValueError, KeyError, TypeError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
