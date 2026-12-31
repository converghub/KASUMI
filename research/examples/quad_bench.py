"""Optional timing experiment for the fixed packet, independent of test gates.

  python3 examples/quad_bench.py --repeats 11

All runs return a state certificate at tau and a heat-plus-strength
certificate at tau, with the same test, data, readouts and order. The
bisection path first targets tau/2 in WP 53 and reserves tau/2 for
integration. That also tightens its state bound. For a timing comparison
at exactly the same required strength accuracy, the second experiment
uses the same absolute radius for the two scalar inversions.
"""
import argparse
from fractions import Fraction as Q
from statistics import median
from time import perf_counter_ns

if __package__:
    from . import drive, quad, quad_eval as core, wave
else:
    import drive
    import quad
    import quad_eval as core
    import wave


CASES = (
    ("axial", 0, Q(5, 2), Q("1e-4"), wave.ZERO_FLOW),
    ("vortex", 2, Q(7, 3), Q("1e-6"), (3, Q(1, 4), Q(-1, 2), Q(1, 3), 0)),
    ("weak", 9, Q(1, 2)+Q("1e-20"), Q("1e-8"), (1, Q("1e-5"), 0, 0, 1)),
    ("large", Q(1, 10000), 10**9, Q("1e-6"), (10, -3, 1, 2, 3)),
)


def _timings(functions, repeats):
    for f in functions:
        f()
    samples = [[] for _ in functions]
    for i in range(repeats):
        for j in range(len(functions)):
            pos = (i+j) % len(functions)
            start = perf_counter_ns()
            functions[pos]()
            samples[pos].append((perf_counter_ns()-start)/1e6)
    return tuple(median(times) for times in samples)


def measure(k, d, tau, flow, repeats):
    k, d = Q(k), Q(d)
    box = (1, Q(32, 5), 1, abs(flow[1])+abs(flow[2]))

    def earlier():
        z = wave.solve(k, d, tau/2, box, flow=flow, joint=True)
        y = core.ledger(1, flow, z["center"], tau/2)
        if z["heat"]["mach_and_same_readout"]+sum(y["loss"]) >= tau:
            raise ArithmeticError("bisection comparison missed tolerance")
        return z["steps"]

    def planned():
        return quad.solve(k, d, tau, flow=flow, planned=True)

    def adaptive():
        return quad.solve(k, d, tau, flow=flow, adaptive=True)

    v, w = planned(), adaptive()
    work = (earlier(), (v["bisections"], v["newton"]), (w["bisections"], w["newton"]))
    if abs(v["center"]-w["center"]) > v["radius"]+w["radius"]:
        raise ArithmeticError("disjoint enclosures")
    duration = _timings((earlier, planned, adaptive), repeats)

    # Count the smallest number of full bisections whose HALF-width is
    # strictly below the planned radius, starting with [1,1+d].
    r = v["radius"]
    steps = (d//(2*r)).bit_length()

    def binary():
        lo, hi = 1, 1+d
        for _ in range(steps):
            mid = (lo+hi)/2
            if drive.response(k, mid) <= d:
                lo = mid
            else:
                hi = mid
        return (lo+hi)/2

    def rounded():
        return list(core.refinements(k, d, r))[-1][1]

    if abs(binary()-rounded()) >= 2*r or rounded() != v["center"]:
        raise ArithmeticError("scalar comparison failed")
    return work, duration, steps, _timings((binary, rounded), repeats)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=11)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("positive repeat count required")
    print("Medians in milliseconds. The full paths return different ancillary data.")
    print("Case    WP53+integration, planned, adaptive     same radius bisection, rounded")
    for label, *params in CASES:
        work, full, steps, scalar = measure(*params, args.repeats)
        print(label, "iterations", work, "matched radius bisections", steps)
        print("    ", *(f"{t:.4f}" for t in full), "   ", *(f"{t:.4f}" for t in scalar))


if __name__ == "__main__":
    main()
