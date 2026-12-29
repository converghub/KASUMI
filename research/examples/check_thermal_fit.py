"""Exact regression checks for conditional WP22 forecast certificates."""
from copy import deepcopy
from fractions import Fraction as Q
import json
from pathlib import Path
from random import Random
import subprocess
import sys
from unittest.mock import patch

import thermal
import thermal_fit as fit


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(("expected rejection", args))


def cli_and_proofs():
    cli = [sys.executable, "-B", "-W", "error", str(Path(fit.__file__))]
    xs, z, eps = ["3/4", "1/2"], "1/4", ["1/100"] * 2
    ys = ["17/32", "23/28"]
    args = (xs, z, ys, eps, 4)
    cmd = cli + ["--samples", *xs, "--target", z, "--noise", *eps, "--modes", "4", "--readings"]
    proof = json.loads(subprocess.check_output(cmd + ys, text=True))
    with patch.object(fit, "simplex", side_effect=AssertionError):
        fit.verify(*args, proof)
    require(proof["status"] == "feasible" and proof["interval"] == ["13607/14560", "5421/5600"]
            and proof["midpoint"] == "34627/36400" and proof["radius"] == "1219/72800", proof)
    absolute = thermal.solve(xs, z, eps, 4)
    require(Q(proof["radius"]) < Q(absolute["radius"]))
    worst = fit.solve(xs, z, absolute["y"], eps, 4)
    require(worst["radius"] == absolute["radius"] and worst["interval"] == absolute["interval"])
    exact = fit.solve(xs, z, ys)
    require(exact["interval"] == ["213/224", "215/224"] and exact["radius"] == "1/224")

    for key in ("midpoint", "radius", "modes", "target", "status"):
        reject(fit.verify, *args, dict(proof, **{key: "0"}))
    for key in ("interval", "samples", "noise", "readings"):
        tmp = deepcopy(proof)
        tmp[key][0] = str(Q(tmp[key][0]) + Q(1, 10**20))
        reject(fit.verify, *args, tmp)
    for key in ("upper", "lower"):
        for field, value in (("p", ["0"] * 4), ("p", ["1", "0", "0", "0"]),
                             ("b", ["0", "0"]), ("b", [0, 0]), ("b", ["1/0", "1"])):
            tmp = deepcopy(proof)
            tmp[key][field] = value
            reject(fit.verify, *args, tmp)
    reject(fit.verify, *args, {})
    reject(fit.verify, xs, z, ["17/32", "1/2"], eps, 4, proof)
    # Individually attainable readings need not admit a common probability.
    impossible = ["1/2", "9/16"]
    args = (xs, z, impossible, eps, 4)
    fail = json.loads(subprocess.check_output(cmd + impossible, text=True))
    with patch.object(fit, "simplex", side_effect=AssertionError):
        fit.verify(*args, fail)
    require(fail["status"] == "infeasible" and "interval" not in fail and
            "midpoint" not in fail and "radius" not in fail and Q(fail["margin"]) > 0)
    for key, value in (("separator", ["0", "0"]), ("margin", "0"), ("radius", "0"),
                       ("readings", ys), ("margin", "-1")):
        reject(fit.verify, *args, dict(fail, **{key: value}))
    neg = json.loads(subprocess.check_output(cli + ["--samples", "1", "--target", z,
                                                   "--noise", "1/10", "--readings", "-1/10"],
                                             text=True))
    require(neg["status"] == "feasible")


def two_modes(rng):
    # For p=(1-w,w), predictions are 1-x+(x-x^2)w. Intersect the exact
    # one-dimensional intervals independently of the linear solver.
    for _ in range(120):
        xs = [Q(rng.randint(1, 6), 7) for _ in range(rng.randrange(7))]
        z = Q(rng.randint(1, 7), 7)
        ys = [Q(rng.randrange(9), 8) for _ in xs]
        eps = [Q(rng.randrange(5), 8) for _ in xs]
        lo, hi = Q(0), Q(1)
        for x, y, e in zip(xs, ys, eps):
            lo = max(lo, (y - e - 1 + x)/(x-x*x))
            hi = min(hi, (y + e - 1 + x)/(x-x*x))
        proof = fit.solve(xs, z, ys, eps, 2)
        if lo > hi:
            require(proof["status"] == "infeasible", proof)
        else:
            require(proof["interval"] == [str(1 - z + (z - z*z)*w) for w in (lo, hi)], proof)


def planted(rng):
    for _ in range(100):
        n = rng.randint(1, 8)
        xs = [Q(rng.randint(1, 4), 4) for _ in range(rng.randint(0, 6))]
        z = Q(rng.randint(1, 8), 8)
        weights = [rng.randint(1, 4) for _ in range(n)]
        p = [Q(w, sum(weights)) for w in weights]
        eps = [Q(rng.randrange(6), 128) for _ in xs]
        ys = [thermal.dot(thermal.response(x, n), p) + rng.choice([-1, 0, 1])*e
              for x, e in zip(xs, eps)]
        proof = fit.solve(xs, z, ys, eps, n)
        lo, hi = map(Q, proof["interval"])
        require(lo <= thermal.dot(thermal.response(z, n), p) <= hi, proof)
        require(Q(proof["radius"]) <= Q(thermal.solve(xs, z, eps, n)["radius"]), proof)
        # Contradict one added exact measurement at the same time.
        bad = fit.solve(xs + [z, z], z, ys + [0, 1], eps + [0, 0], n)
        require(bad["status"] == "infeasible", bad)


def main():
    cli_and_proofs()
    rng = Random(22071)
    two_modes(rng)
    planted(rng)
    z = Q(1, 4)
    for n in (1, 4, 12):
        for xs, ys in (([], []), ([1], [0]), ([1]*8, [0]*8)):
            proof = fit.solve(xs, z, ys, modes=n)
            require(proof["interval"] == [str(1-z), str(1-z**n)])
        for y in (1-z, 1-z**n):
            # These exact endpoint forecasts need not fit the input bit limit
            # for other choices of z.
            proof = fit.solve([z, z], z, [y, y], modes=n)
            require(proof["radius"] == "0" and proof["midpoint"] == str(y))
    for args in (([0], z, [0]), ([1], z, [None]), ([1], z, []), ([1], z, None),
                 ([1], z, [0], [-1]), ([1], z, [0], []), ([], z, [], [], 13),
                 ([1], z, ["0/0"]), ([1], z, [Q(1, 2**32)]), ([1]*9, z, [0]*9)):
        reject(fit.solve, *args)
    print("PASS: 120 two-mode comparisons, 100 planted and 100 impossible cases,"
          " CLI, endpoints, limits, tampering and global bounds")


if __name__ == "__main__":
    main()
