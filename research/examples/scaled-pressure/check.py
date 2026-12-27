"""Check all result rows and derive paired statistics with the Python standard library."""
import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import re
from statistics import median

from variants import BASE, HERE, METHODS, SHIFTS, check, verify_sources


def require(ok, *args):
    if not ok:
        raise ValueError(args)


def pole(case, offset, name):
    """Closed form on uniform transverse modes of the two 5 x 4 x 4 tests."""
    a, r, t0 = {"unit": (Q(3, 4), 1, 12), "dense": (Q(3, 2), 16, 9)}[case]
    t = t0 + Q(offset)
    u = (t - a) / (3 + a)
    v = 1 + u/a
    require((a+1)*v - (v+u) == a and (2+a)*(v+u) - 2*v == t, "inverse")
    eta = r*t*(6+a)/(6+r*t)
    alpha = 2*a + eta
    base = 2*a + t
    d = base - eta*u
    p = (Q((12-t)*(16*t+15), 20*(t+6)) if case == "unit"
         else Q((9-t)*(32*t+6), 3*(16*t+6)))
    require(d == p and (d == 0) == (offset == 0), "pole polynomial", case)
    if name == "legacy":
        return d
    if name == "scaled":
        require(alpha > 0, "sum of scaled storage")
        return alpha
    peak, gamma = SHIFTS[name]
    gamma = Q(gamma)
    beta = max(0, u if peak else (gamma*base-d)/alpha)
    shifted = d + beta*alpha
    require(shifted >= gamma*base > 0, "lost margin")
    if not peak:
        require(shifted == max(d, gamma*base), "shift not minimal")
    return shifted


def by_key(path, columns):
    with path.open() as f:
        lines = list(csv.DictReader(f))
    table = {tuple(r[c] for c in columns): r for r in lines}
    require(len(lines) == len(table) > 0, "duplicate or missing rows", path.name)
    return table


def archived():
    with (BASE / "data/adaptive.csv").open() as f:
        index = {}
        for r in csv.DictReader(f):
            key = (r["case"], r["frame"])
            if key not in index or r["method"] == "strip_dc":
                index[key] = r
    require(len(index) == 111, "unexpected WP11 revision")
    return index


def schedule(key, i):
    def priority(name):
        return hashlib.sha256(repr(("scaled-mean-14", key, name)).encode()).digest()
    return sorted(METHODS, key=priority)[i:] + sorted(METHODS, key=priority)[:i]


def expected(full, history):
    inputs = history if full else ((c, "0") for c in ("uniform", "tiny", "point", "oblique", "mist"))
    jobs = {("wp11", case, f, "strip_dc") for case, f in inputs}
    exponents = (None, -40, -30, -20, -10, -6, -3, -1, 0, 1, 2, 4, 6, 8, 10)
    mach = {f"{c}_{i:02d}": Q(0) if j is None else Q(2)**j
            for c in ("layer", "wave", "fronts")
            for i, j in enumerate(exponents) if full or i in (0, 8, 14)}
    jobs.update(("acoustic", name, f, "strip_dc") for name in mach
                for f in (("0", "1") if full else ("0",)))
    offsets = [Q(0)] + [s*Q(2)**j for j in (-49, -36, -30, -26, -20, -17, -12, -8, -4, 0)
                         for s in (-1, 1)]
    jobs.update(("pole", name, str(i), system)
                for name in ("unit", "dense")
                for i in (range(21) if full else (0, 7, 20)) for system in ("strip_dc", "full_dc"))
    return jobs, mach, offsets


def audit(directory):
    verify_sources()
    meta = json.loads((directory / "run.json").read_text())
    require(meta["methods"] == list(METHODS) and meta["eps"] == 1.e-9 and meta["cap"] == 3000
            and meta["verifier_workers"] == 8 and meta["order"] == "scaled-mean-14", "configuration")
    full = meta["full"]
    passes = meta["passes"]
    require(type(full) is bool and passes == (len(METHODS) if full else 1), "repetition count")
    require(set(meta["hashes"]) == {"results.csv", "times.csv", "measure.py", "variants.py",
                                    "cases.py", "response.diff", "scaled.diff"}, "file set")
    for filename, h in meta["hashes"].items():
        check((directory if filename.endswith(".csv") else HERE) / filename, h)
    dimensions = ("suite", "case", "frame", "system", "method")
    results = by_key(directory / "results.csv", dimensions)
    times = by_key(directory / "times.csv", (*dimensions, "pass"))
    history = archived()
    jobs, mach, offsets = expected(full, history)
    require(set(results) == {(*k, m) for k in jobs for m in METHODS}, "incomplete results")
    require(set(times) == {(*k, m, str(p)) for k in jobs if k[0] == "wp11"
                           for m in METHODS for p in range(passes)}, "incomplete timings")
    matched = Counter()
    for key in sorted(jobs):
        suite, name, step, system = key
        frame = int(step)
        if suite == "wp11":
            for p in range(passes):
                for slot, method in enumerate(schedule((suite, name, frame, system), p)):
                    t = times[(*key, method, str(p))]
                    require(int(t["order"]) == slot, "benchmark order", key, p)
                    setup, update, pressure, verified, total = (
                        float(t[x]) for x in ("setup_ms", "update_ms", "wall_ms", "certified_ms", "total_ms"))
                    require(0 <= update <= pressure and 0 <= setup and pressure+setup <= verified
                            <= total < math.inf, "timing ledger", key, p)
        signatures = set()
        for method in METHODS:
            r = results[(*key, method)]
            status = r["status"]
            require(re.fullmatch("[0-9a-f]{64}", r["input_hash"]), "input digest", key)
            signatures.add(r["input_hash"])
            if suite == "wp11" and method == "legacy":
                prior = history[(name, step)]
                same = r["input_hash"] == prior["input_sha256"]
                matched["input"] += same
                if meta["strict"]:
                    require(same, "WP11 inputs", key)
                if prior["method"] == system:
                    same = r["state_hash"] == prior["state_sha256"]
                    matched["eligible"] += 1
                    matched["state"] += same
                    if meta["strict"]:
                        require(same, "historical solution", key)
            if suite == "acoustic":
                require(Q(r["mach"]) == mach[name], "reference Mach", key)
            if suite == "pole":
                delta = Q(r["delta"])
                require(delta == offsets[frame], "pole offset", key)
                d = pole(name, delta, method)
                if not d:
                    require(status == "denominator", "exact pole not detected", key)
            if status != "ok":
                require(suite == "pole" and method == "legacy" and
                        status in ("denominator", "cap", "residual"), "solver failure", key, method)
                if status == "cap":
                    require(int(r["its"]) == 3000, "wrong iteration limit", key)
                if status == "residual":
                    require(float(r["defect"]) > 1.e-9, "wrong physical rejection", key)
                continue
            require(0 <= int(r["its"]) <= 3000 and 0 <= int(r["restarts"]) <= int(r["its"]),
                    "iteration counts", key)
            require(0 <= float(r["defect"]) <= 1.e-9 and
                    0 <= Q(r["equation_upper"]) <= Q(1, 10**9), "all-cell threshold", key)
            require(re.fullmatch("[0-9a-f]{64}", r["state_hash"]) and
                    re.fullmatch("[0-9a-f]{64}", r["proof_hash"]), "output digests", key)
            lo, hi = Q(r["signed_error_lower"]), Q(r["signed_error_upper"])
            sign = "positive" if lo > 0 else "negative" if hi < 0 else "undetermined"
            require(lo <= hi and r["sign"] == sign, "work sign", key)
            ep, ef = Q(r["blended_pressure_upper"]), Q(r["blended_flux_upper"])
            require(0 <= ep <= ef, "error bounds", key)
            if suite == "pole":
                require(0 <= Q(r["exact_p"]) <= ep and 0 <= Q(r["exact_f"]) <= ef,
                        "exact reference exceeded", key, method)
        require(len(signatures) == 1, "mismatched input", key)
    print(f"{len(results)} results, {len(times)} timing rows, WP11 input matches {matched['input']}, "
          f"eligible output matches {matched['state']}/{matched['eligible']}")
    return results, times, passes


def summarize(results, times, passes):
    print("suite method pass/all iterations(max,sum) maximum_bounds(equation,pressure,flux)"
          " identical_to_legacy signed(+,-,?)")
    for suite in ("wp11", "acoustic", "pole"):
        for method in METHODS:
            rows = [r for r in results.values() if r["suite"] == suite and r["method"] == method]
            ok = [r for r in rows if r["status"] == "ok"]
            counts = [int(r["its"]) for r in ok]
            bounds = [max(float(r[f]) for r in ok)
                      for f in ("equation_upper", "blended_pressure_upper", "blended_flux_upper")]
            matches = sum(r["state_hash"] == results[(suite, r["case"], r["frame"], r["system"],
                                                      "legacy")]["state_hash"] for r in ok)
            signs = [sum(r["sign"] == x for r in ok) for x in ("positive", "negative", "undetermined")]
            print(suite, method, f"{len(ok)}/{len(rows)}", f"{max(counts)},{sum(counts)}",
                  ",".join(format(x, ".9g") for x in bounds), matches, ",".join(map(str, signs)))
    counts = Counter((r["case"], r["system"], r["status"]) for r in results.values()
                     if r["suite"] == "pole" and r["method"] == "legacy")
    print("Pole, legacy", dict(sorted(counts.items())))
    if passes == 1:
        return
    print("field method median_sum_ms median_ratio range_ratios wins/passes paired_median")
    for key in ("wall_ms", "certified_ms", "total_ms", "update_ms"):
        by_pass = defaultdict(float)
        paired = defaultdict(list)
        for row in times.values():
            name, i = row["method"], int(row["pass"])
            t = float(row[key])
            by_pass[name, i] += t
            original = times[("wp11", row["case"], row["frame"], row["system"], "legacy", str(i))]
            if t > 0:
                paired[name].append(float(original[key]) / t)
        for name in METHODS:
            sums = [by_pass[name, i] for i in range(passes)]
            ratios = [by_pass["legacy", i] / sums[i] for i in range(passes)]
            print(key, name, f"{median(sums):.3f} {median(ratios):.6f} "
                  f"{min(ratios):.6f}..{max(ratios):.6f}",
                  f"{sum(t > 1 for t in ratios)}/{passes}", f"{median(paired[name]):.6f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path, default=HERE / "data")
    summarize(*audit(parser.parse_args().directory.resolve()))
