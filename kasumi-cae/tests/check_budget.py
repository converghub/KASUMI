"""Exhaustive tests of rank bounds and budgeted changes of a rounded scalar.

Run with PYTHONPATH=. build/runtime/bin/python -W error tests/check_budget.py
from kasumi-cae. The data here are exact scalar effects, not flow snapshots.
"""

from fractions import Fraction
from itertools import combinations, product
from math import nextafter

from solvers.ties import sensitivity


def windows():
    # Around 1, the two midpoints sit four grid units above and two
    # below. Around the odd neighbor both endpoints are open. Include
    # both signed underflow results and the exact real zero.
    one = Fraction(1)
    u = Fraction(1, 2**55)
    v = Fraction(nextafter(0, 1)) / 2
    points = [
        (one, u),
        (one + 8 * u, u),
        (one - 4 * u, u),
        (one + 4 * u, u),
        (one - 2 * u, u),
        (-one, u),
        (-one - 8 * u, u),
        (-v, v),
        (Fraction(0), v),
        (v, v),
        (2 * v, v),
    ]
    for base, step in points:
        word = float(base).hex()
        accepted = {n for n in range(-16, 17) if float(base + step * n).hex() == word}
        assert accepted and accepted == set(range(min(accepted), max(accepted) + 1))
        yield base, step, accepted


def dual(effects, k):
    """Minimum threshold bound on a half-integer grid, scaled by two.

    Effects are integers from -3 to 3. A minimizing threshold belongs
    to the nonnegative breakpoints, or is zero.
    """
    return min(k * t + sum(max(2 * a - t, 0) for a in effects) for t in range(9))


def signs(effects, sign):
    return sorted(
        (i for i, value in enumerate(effects) if sign * value > 0),
        key=lambda i: -sign * effects[i],
    )


def check_word(effects, base, step, best):
    """Exercise the production minimum-change query with exact test inputs."""
    scale = step.denominator
    assert step.numerator == 1 and (base * scale).denominator == 1
    record = {
        "scale": str(scale),
        "midpoints": {
            "state": "nearest",
            "rows": [[i, str(x)] for i, x in enumerate(effects)],
        },
    }
    report = sensitivity(
        record, [1], Fraction(1), int(base * scale), (base, base), float(base)
    )
    result = report["word"]
    if best is None:
        assert result["state"] == "stable", (effects, base, result)
        return
    assert result["state"] == "changes" and result["minimum"] == best, (
        effects,
        base,
        result,
    )
    ids = result["faces"]
    assert len(set(ids)) == len(ids) == best and all(0 <= i < len(effects) for i in ids)
    endpoint = base + step * sum(effects[i] for i in ids)
    assert Fraction(result["endpoint"]) == endpoint
    assert result["hex"] == float(endpoint).hex() != float(base).hex()


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    cases = list(windows())
    trials = budgets = decisions = exhaustive = queries = 0
    for n in range(6):
        subsets = [(k, s) for k in range(n + 1) for s in combinations(range(n), k)]
        for effects in product((-3, -1, 0, 1, 3), repeat=n):
            trials += 1
            all_out = [(k, sum(effects[i] for i in s)) for k, s in subsets]
            exhaustive += len(all_out)
            pos = signs(effects, 1)
            neg = signs(effects, -1)
            first = [None] * len(cases)
            for k in range(n + 3):
                budgets += 1
                high = sum(effects[i] for i in pos[:k])
                low = sum(effects[i] for i in neg[:k])
                attained = {x for j, x in all_out if j <= k}
                assert high == max(attained) and low == min(attained)
                assert dual(effects, k) == 2 * high
                assert dual(tuple(-x for x in effects), k) == -2 * low
                for j, (_, _, window) in enumerate(cases):
                    decisions += 1
                    accept = low in window and high in window
                    assert accept == (attained <= window)
                    if not accept and first[j] is None:
                        first[j] = k
                        assert (low not in window and len(neg[:k]) == k) or (
                            high not in window and len(pos[:k]) == k
                        )
            for j, (base, step, window) in enumerate(cases):
                best = min((k for k, x in all_out if x not in window), default=None)
                assert first[j] == best
                check_word(effects, base, step, best)
                queries += 1
    assert (trials, budgets, exhaustive, decisions, queries) == (
        3906,
        30273,
        111111,
        333003,
        42966,
    )
    print(f"PASS {trials} arrays, {exhaustive} subsets and {budgets} budgets.")
    print(
        f"{decisions} interval tests and {queries} minimum-change queries in {len(cases)} binary64 cells."
    )


if __name__ == "__main__":
    main()
