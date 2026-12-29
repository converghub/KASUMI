"""WP 23 regression checks for the free-rate rational heat certificates."""
import sys
from copy import deepcopy
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from random import Random
from subprocess import check_output, run
from tempfile import TemporaryDirectory
from unittest.mock import patch

import free_heat as fh


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(("expected rejection", args))


def bounds(proof):
    return Q(proof["lower"]), Q(proof["upper"])


def paper_examples():
    # At time 1 use x=1/2 versus equal masses at delta and 1-delta.
    # These readings agree and the gap at time 2 is (1-2 delta)^2 / 4.
    exact = fh.solve([1], 2)
    require(exact["a"] == "1/8" and exact["b"] == ["1"], exact)
    require(bounds(exact) == ((1 - 2*fh.EDGE)**2 / 8, Q(1, 8)), exact)
    # Letting delta decrease to zero proves sharpness without ever using
    # a zero or infinite rate in the pair.
    for k in (2, 8, 16, 24, 30):
        delta = Q(1, 2**k)
        witness = dict(exact, x=list(map(str, [delta, Q(1, 2), 1-delta])),
                       lower=str((1 - 2*delta)**2 / 8))
        fh.verify([1], 2, None, witness)
    plain = fh.solve([1, 2], 3)
    noisy = fh.solve([1, 2], 3, ["1/100"] * 2)
    require(bounds(plain) == (Q(35184359505921, 1125899906842624), Q(1, 32)), plain)
    require(bounds(noisy) == (Q(182518892462083, 3518437208883200), Q(83, 1600)), noisy)
    for proof in (plain, noisy):
        require(proof["a"] == "1/32" and proof["b"] == ["-9/16", "3/2"], proof)
    cmd = [sys.executable, "-B", "-W", "error", str(Path(fh.__file__)),
           "--samples", "1", "2", "--target", "3", "--noise", "1/100", "1/100"]
    text = check_output(cmd, text=True)
    require(text == check_output(cmd, text=True) and fh.parse(text) == noisy)
    with TemporaryDirectory() as directory:
        path = Path(directory)/"proof.json"
        path.write_text(text, encoding="utf-8")
        check = cmd + ["--verify", str(path)]
        require(check_output(check, text=True).startswith("PASS: "))
        path.write_text(text.replace('"83/1600"', '"1/32"'), encoding="utf-8")
        require(run(check, check=False, capture_output=True).returncode == 2)
    with patch.object(fh, "linear_program", side_effect=AssertionError("unexpected LP")):
        fh.verify([1, 2], 3, ["1/100"] * 2, noisy)
    return exact, plain, noisy


def controls():
    rng = Random(2311)
    for _ in range(80):
        t = rng.randint(1, 12)
        times = [rng.randint(1, 12) for _ in range(rng.randint(0, 5))]
        b = [Q(rng.randint(-5, 5), rng.randint(1, 7)) for _ in times]
        left, right = sorted(rng.sample([Q(i, 13) for i in range(14)], 2))
        z = Q(rng.randint(0, 19), 19)
        degree = max(times + [t])

        def evaluate(v, degree=degree, z=z):
            return sum(c * comb(degree, i) * (1-z)**(degree-i) * z**i for i, c in enumerate(v))

        def value(x, t=t, b=b, times=times):
            return 1 - x**t - sum(v*(1 - x**s) for v, s in zip(b, times))

        require(evaluate(fh.controls(times, t, b)) == value(z), times, t)
        coeff = {s: fh.restricted_power(s, degree, left, right) for s in times + [t]}
        terms = [1 - coeff[t][i] - sum(v*(1-coeff[s][i]) for v, s in zip(b, times))
                 for i in range(degree+1)]
        require(evaluate(terms) == value(left*(1-z) + right*z), terms, times, t)


def closed_forms():
    # From t to t+1, the deviation x^t(1-x) attains its maximum at t/(t+1).
    # A point mass there and mixtures approaching the endpoints match the
    # reading up to the noise allowance. Reversing time swaps the residual sign.
    count = 0
    for t in (1, 2, 3, 4, 5, 7, 11, 31):
        x = Q(t, t+1)
        for s, target in ((t, t+1), (t+1, t)):
            for eps in (Q(0), Q(1, 100)):
                risk = x**t * (1-x) / 2 + eps
                lo, hi = bounds(fh.solve([s], target, [eps], rounds=4))
                require(lo <= risk <= hi and hi-lo < Q(1, 1000), lo, risk, hi, t)
                count += 1
    return count


def refinement():
    tight = Q(1, 100)
    for times, target, eps in (([1, 2], 4, None), ([5, 1], 3, [tight, 0]),
                               ([1, 1, 2], 5, [tight, 0, tight])):
        low, high = Q(0), Q(1, 2)
        for rounds in (0, 1, 4, 8):
            lo, hi = bounds(fh.solve(times, target, eps, rounds))
            require(low <= lo <= hi <= high, lo, hi, times)
            low, high = lo, hi
        require(high-low < Q(1, 100000), times, low, high)
    # The best monic degree-nine approximation on [0,1] has uniform
    # norm 2^-17 by scaling the Chebyshev polynomial T_9.
    lo, hi = bounds(fh.solve(list(range(1, 9)), 9, rounds=0))
    require(0 < lo <= Q(1, 2**17) <= hi, lo, hi)
    require(bounds(fh.solve([1, 1], 1, [tight, 0])) == (0, 0))
    require(bounds(fh.solve([1, 1], 1, [tight, 1])) == (tight, tight))
    for times, eps in (([], []), ([2], [1])):
        require(bounds(fh.solve(times, 1, eps)) == (Q(1, 2)-fh.EDGE, Q(1, 2)))


def negative(exact, plain, noisy):
    for times, t, e in (([0], 2, None), ([1], 0, None), ([1.0], 1, None), ([1], True, None),
                        ([1], 1, [True]), ([1], 1, [-1]), ([1], 1, []), ([1], 1, ["1/0"]),
                        ([1], 33, None), ([1]*9, 1, None), ([], 1, [0]), ([1], 2, [Q(1, 2**32)])):
        reject(fh.solve, times, t, e)
    for rounds in (-1, 17, True):
        reject(fh.solve, [1], 2, None, rounds)
    reject(fh.parse, '{"upper":"1","upper":"2"}')
    reject(fh.verify, [1], 2, None, {})
    reject(fh.verify, [1, 2], 3, None, noisy)
    reject(fh.verify, [1, 2], 3, [Q(1, 100)] * 2, plain)
    for key in ("x", "p", "q", "y", "b", "noise"):
        proof = deepcopy(plain)
        proof[key][0] = str(Q(proof[key][0]) + Q(1, 1024))
        reject(fh.verify, [1, 2], 3, None, proof)
    for key, value in (("partition", ["0", "1/8"]), ("partition", ["0", "1/2", "1/2", "1"]),
                       ("partition", ["1/8", "0", "1"]), ("partition", ["0", "1"]),
                       ("a", "0"), ("upper", "1/7"), ("lower", "1/8"), ("samples", [True]),
                       ("target", 2.0), ("x", ["0", "1/2", "1"]), ("q", [0, 1, 0])):
        reject(fh.verify, [1], 2, None, dict(exact, **{key: value}))
    # The endpoints alone make the candidate rule y look exact. Testing the
    # entire cell rejects it. Also refuse a sharp but nonphysical endpoint pair.
    bogus = dict(exact, partition=["0", "1"], x=["1/2"], p=["1"], q=["1"],
                 a="0", upper="0", lower="0")
    reject(fh.verify, [1], 2, None, bogus)
    reject(fh.verify, [1], 2, None, dict(exact, x=["0", "1/2", "1"], lower="1/8"))


def main():
    records = paper_examples()
    controls()
    count = closed_forms()
    refinement()
    negative(*records)
    print(f"PASS: {count} analytic comparisons, 80 Bernstein identities, refinement, CLI and tampering")


if __name__ == "__main__":
    main()
