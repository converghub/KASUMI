"""Exercise the field exporter against explicit dense drag and analytic data."""
import csv
from fractions import Fraction as Q
import io
import json
from math import fsum, isclose, pi, sqrt
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import replay_thermal
import thermal
import thermal_fields as fields


def require(ok, *details):
    if not ok:
        raise AssertionError(details)


def equal(x, y):
    require(isclose(x, y, abs_tol=5e-14, rel_tol=2e-13), x, y)


def edge(d, e, n):
    # Read the two actual signs rather than using array offsets.
    k = 1/(2*n)
    if d["vertex"] and (d["i"], d["j"]) == (e["i"], e["j"]):
        if d["sign_i"] != e["sign_i"] and d["sign_j"] == e["sign_j"]:
            k += d["i"]/4
        if d["sign_i"] == e["sign_i"] and d["sign_j"] != e["sign_j"]:
            k += d["j"]/4
    return k


def dense(rows):
    for d in rows:
        v, temp = d["vy"], d["temperature"]
        weights = [edge(d, e, len(rows)) for e in rows]
        equal(d["drag_y"], fsum(k*(v-e["vy"]) for k, e in zip(weights, rows)))
        equal(d["heat_rate"], fsum(k*(v-e["vy"])**2/2 for k, e in zip(weights, rows)))
        equal(d["exchange_out"], fsum(k*(temp-e["temperature"]) for k, e in zip(weights, rows)))


def check(p, q, x, mach, reference=False):
    states = []
    errors = {"momentum": 0.0, "energy": 0.0, "heat": 0.0, "rate": 0.0}
    for high, w in ((True, p), (False, q)):
        rows = list(fields.snapshot(p, q, high, x, mach, 0.0))
        states.append(rows)
        require(len(rows) == 4*len(w)**2 + 1)
        star = rows[0]
        equal(star["vx"]/sqrt(1.4*star["pressure"]), mach)
        equal(fsum(d["vy"] for d in rows), 0)
        equal(fsum(d["exchange_out"] for d in rows), 0)
        require(fsum(d["entropy_source"] for d in rows) > 0)
        remaining = sum(v*x**(i+1) for i, v in enumerate(w))
        heat_rate = sum(v*(i+1)*x**(i+1) for i, v in enumerate(w))
        equal(fsum(d["vy"]**2/2 for d in rows), float(remaining))
        total_rate = fsum(d["heat_rate"] for d in rows)
        equal(total_rate, float(heat_rate))
        drop = 1 - fsum(d["vy"]**2/2 for d in rows)
        equal(drop, float(1-remaining))
        errors["heat"] = max(errors["heat"], abs(drop - float(1-remaining)))
        errors["rate"] = max(errors["rate"], abs(total_rate - float(heat_rate)))
        for d in rows:
            equal(d["momentum_residual_y"], 0)
            equal(d["energy_residual"], 0)
            errors["momentum"] = max(errors["momentum"], abs(d["momentum_residual_y"]))
            errors["energy"] = max(errors["energy"], abs(d["energy_residual"]))
            equal(d["cumulative_mixture_heat"], float(1-remaining))
            equal(d["total_energy"], 2+1.4*0.4*mach*mach)
            require(d["temperature"] >= 1.5 and d["heat_rate"] >= 0)
        if reference:
            dense(rows)
    for a, b in zip(*states):
        for key in ["vx", "total_energy", "density", "curl_y"]:
            equal(a[key], b[key])
        if x == 1:
            equal(a["temperature"], b["temperature"])
            equal(abs(a["vy"]), abs(b["vy"]))
        if a["vertex"] == 0:
            equal(a["pressure"], b["pressure"])
            equal(a["vy"], b["vy"])
    return errors


def cli(proof, bad):
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"proof.json"
        cmd = [sys.executable, "-B", "-W", "error", str(Path(fields.__file__)), str(path)]
        path.write_text(json.dumps(proof))
        text = subprocess.check_output(cmd+["--mach", "2", "--heights", "0", str(pi/2)],
                                       text=True)
        rows = list(csv.DictReader(io.StringIO(text)))
        require(len(rows) == 1040)
        equal(float(rows[-1]["curl_y"]), 0)
        equal(float(rows[-1]["vx"])-float(rows[0]["vx"]), 1)
        for key, value in [("--at", "0"), ("--at", "2"), ("--mach", "-1"),
                           ("--mach", "inf"), ("--heights", "nan"), ("--at", "1/0")]:
            result = subprocess.run(cmd+[key, value], capture_output=True)
            require(result.returncode and not result.stdout)
        for invalid in (bad, dict(proof, radius="0")):
            path.write_text(json.dumps(invalid))
            result = subprocess.run(cmd, capture_output=True)
            require(result.returncode and not result.stdout)


def main():
    exact, noisy, fit, bad = replay_thermal.examples()
    errors = []
    for proof in (exact, noisy, fit, thermal.solve([], "1/3", modes=1)):
        p, q = fields.pair(proof)
        for mach in [0, 1e-8, 1, 10, 1e6]:
            for x in map(Q, [1, "3/4", "1/2", "1/4"]):
                errors.append(check(p, q, x, mach, reference=(mach == 1)))
    p, q = fields.pair(thermal.solve(["4/5", "3/5", "2/5", "1/5"], "1/8", modes=12))
    errors.append(check(p, q, Q(1, 8), 3, reference=True))
    print("Max absolute discrepancies:", {k: max(e[k] for e in errors) for k in errors[0]})
    cli(exact, bad)
    print("PASS: 81 field pairs, dense graph through 577 vertices, Mach 0 to 1e6, CSV and rejection")


if __name__ == "__main__":
    main()
