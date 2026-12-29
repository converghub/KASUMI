"""Exact regression checks for the WP22 thermal forecast examples."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
import json
from math import prod
from pathlib import Path
from random import Random
import subprocess
import sys

import thermal
import replay_thermal


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(("expected rejection", args))


def example():
    args = (["3/4", "1/2"], "1/4", ["0", "0"], 4)
    cli = [sys.executable, "-B", "-W", "error", str(Path(thermal.__file__)),
           "--samples", *args[0], "--target", args[1], "--noise", *args[2], "--modes", "4"]
    proof = json.loads(subprocess.check_output(cli, text=True))
    thermal.verify(*args, proof)
    require(proof["radius"] == "1/224" and proof["y"] == ["17/32", "23/28"] and
            proof["interval"] == ["213/224", "215/224"] and
            proof["a"] == "69/224" and proof["b"] == ["-5/7", "5/4"], proof)
    for key in ("p", "q", "interval", "y", "b", "samples", "noise"):
        tampered = deepcopy(proof)
        tampered[key][0] = str(Q(tampered[key][0]) + Q(1, 10**20))
        reject(thermal.verify, *args, tampered)
    for key in ("a", "radius", "target"):
        reject(thermal.verify, *args, dict(proof, **{key: "0"}))
    reject(thermal.verify, *args, dict(proof, modes=5))
    reject(thermal.verify, *args, dict(proof, radius="1/0"))
    reject(thermal.verify, *args, dict(proof, radius=0))
    reject(thermal.verify, *args, {})
    reject(thermal.verify, *args, dict(proof, p=proof["p"][:-1]))
    noisy = thermal.solve(args[0], args[1], ["1/100"] * 2, 4)
    require(noisy["radius"] == "49/2080" and noisy["interval"] == ["463/520", "15/16"],
            noisy)
    # Replacing both the problem and the claimed tolerance cannot preserve
    # the certificate. A smaller bound breaks feasibility and a larger one
    # breaks the upper bound.
    for e in ("1/101", "1/99"):
        reject(thermal.verify, args[0], args[1], [e, e], 4, dict(noisy, noise=[e, e]))


def grids():
    nodes = [Q(j, 7) for j in range(1, 7)]
    count = 0
    for m in range(5):
        for xs in combinations(nodes, m):
            n = m + 2
            A = [thermal.response(x, n) for x in xs]
            for z in (Q(1), Q(1, 7), Q(3, 7), Q(3, 8), Q(1, 30)):
                r = z * (1-z) / 2 * prod(abs(x-z) / (1+x) for x in xs)
                proof = thermal.solve(xs, z)
                require(Q(proof["radius"]) == r, proof, r)
                # The general optimizer must also attain the closed formula.
                f = thermal.response(z, n)
                p, q, a, b = thermal.linear_program(A, f, [Q(0)] * m)
                require(thermal.dot(f, p) - thermal.dot(f, q) == 2*r, xs, z)
                require(max(abs(f[i] - a - sum(b[j]*A[j][i] for j in range(m)))
                            for i in range(n)) == r, xs, z)
                count += 1
    return count


def noisy_cases():
    rng = Random(2207)
    for _ in range(100):
        n = rng.randint(1, 7)
        xs = [Q(rng.randint(1, 7), 7) for _ in range(rng.randint(0, 5))]
        z = Q(rng.randint(1, 9), 9)
        eps = [Q(rng.randint(0, 3), 120) for _ in xs]
        r = Q(thermal.solve(xs, z, eps, n)["radius"])
        larger = Q(thermal.solve(xs, z, [e + Q(1, 60) for e in eps], n)["radius"])
        require(0 <= r <= larger <= (z - z**n)/2, n, xs, z, eps)


def main():
    reject(thermal.solve, "11", "1/2", "10")
    reject(thermal.solve, [1, 1], "1/2", "10")
    reject(replay_thermal.parse, '{"radius":"1","radius":"0"}')
    reject(replay_thermal.parse, '{"lower":{"b":[],"b":["1"]}}')
    example()
    count = grids()
    noisy_cases()
    half = Q(1, 2)
    z = Q(1, 4)
    for n in (1, 2, 5, 12):
        bound = (z-z**n)/2
        for xs, eps in (([], []), ([1], [0]), ([half], [1])):
            require(Q(thermal.solve(xs, z, eps, n)["radius"]) == bound, n)
        require(thermal.solve([z], z, modes=n)["radius"] == "0", n)
        # A looser duplicate of a sensor adds no information.
        r = thermal.solve([half], z, ["1/100"], n)["radius"]
        require(thermal.solve([half, half], z, ["1/30", "1/100"], n)["radius"] == r, n)
    for args in (([0], z), ([half], 0), ([2], z), ([half], z, [-1]),
                 ([half], z, []), ([], z, [], 0), ([], z, [], 13),
                 ([half] * 9, z), ([], Q(1, 2**32)), ([], "1e50"), ([], "1/0")):
        reject(thermal.solve, *args)
    print(f"PASS: {count} grid comparisons, 100 paired noise tests, CLI, limits and tampering")


if __name__ == "__main__":
    main()
