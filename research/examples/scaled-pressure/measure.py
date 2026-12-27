"""Compare six direct choices of the interface correction. No retry or fallback."""
import argparse
from contextlib import ExitStack
import csv
from fractions import Fraction as Q
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

from variants import BASE, GRID, HERE, METHODS, build, verify_sources

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"

verify_sources()
sys.path.insert(0, str(GRID))
import numpy as np
import scipy
from cascade_adaptive import PressureStep, compile_adaptive
from cascade_adaptive_bench import CASES, HOLDOUT
from cascade_band import CAP, EPS, require
from cascade_band_bench import digest
from cascade_band_exact import exact, fractions, edges, solve_reference
from cases import OFFSETS, POLES, Pole, sweep

KEY = ("suite", "case", "frame", "system")
FLAGS = ("its", "restarts", "jump_faces", "storage_cells")
BOUNDS = ("equation_upper", "blended_pressure_upper", "blended_flux_upper",
          "signed_error_lower", "signed_error_upper", "sign")
MEASURE = ("setup_ms", "update_ms", "wall_ms", "certified_ms", "total_ms")
RESULT = (*KEY, "method", "input_hash", "mach", "delta", "status", *FLAGS,
          "defect", *BOUNDS, "state_hash", "proof_hash", "exact_p", "exact_f")
TIMER = (*KEY, "method", "pass", "order", *MEASURE)
SEED = "scaled-mean-14"


def sorted_methods(key, repeat):
    def position(name):
        return hashlib.sha256(repr((SEED, key, name)).encode()).digest()
    choices = sorted(METHODS, key=position)
    offset = repeat % len(choices)
    return choices[offset:] + choices[:offset]


def exact_pole(data, obj, cert, bounds, reference):
    """Compare only after acceptance. The verifier itself never gets the reference."""
    checked = exact(data, obj.p, obj.f, cert.h, bounds, reference)
    ep, ef = checked["exact_pressure_rounded_up"], checked["exact_flux_rounded_up"]
    p0, f0 = reference
    p, f = map(fractions, (obj.p, obj.f))
    rho, sigma = map(fractions, data[:2])
    # Stored work minus exact work, with no reference to the implementation
    # of either the scaled solve or the integer work enclosure.
    error = sum((rho[i] + rho[j]) * (f0[k]**2 - f[k]**2) / 4
                for k, i, j in edges(obj.p.shape))
    error += sum(s * (u**2 - v**2) / 2 for s, u, v in zip(sigma, p0, p))
    require(cert.work["lo"] <= error <= cert.work["hi"], "signed work")
    return ep, ef


def solve(plan, data, row):
    try:
        obj, cert, bounds, log = plan.solve(data)
    except ArithmeticError as error:
        log = plan.last
        if error.args == (b"singular DC projection",):
            row["status"] = "denominator"
        elif log.get("code") in (1, 2):
            row["status"] = {1: "cap", 2: "residual"}[log["code"]]
        else:
            raise
        obj = cert = bounds = None
    else:
        row.update(status="ok", state_hash=digest(obj.p, obj.f),
                   proof_hash=digest(cert.h, cert.log, cert.var))
        row.update((k, log[k]) for k in BOUNDS)
    if "its" in log:
        row.update((k, int(log[k])) for k in FLAGS)
        row["defect"] = float(log["defect"])
    return obj, cert, bounds, log


def simulate(libs, integers, suite, problem, system, frames, repeat, records,
             results, times, references, anchors, strict):
    label = problem.name
    with ExitStack() as stack:
        plans = {}
        for name, lib in libs.items():
            step = PressureStep(lib, integers, problem.shape, problem.w, problem.contrast,
                                problem.storage, first=getattr(problem, "first", None),
                                layers=problem.profiles(), workers=8, fixed=system)
            stack.callback(step.close)
            plans[name] = step
        for frame in frames:
            data = problem.data(frame)
            fingerprint = digest(*data)
            key = (suite, label, frame, system)
            prior = anchors.get((label, frame)) if suite == "wp11" else None
            if strict and prior is not None:
                require(prior["input_sha256"] == fingerprint, "input differs from WP11", key)
            for order, name in enumerate(sorted_methods(key, repeat)):
                row = dict(zip(KEY, key))
                row.update(method=name, input_hash=fingerprint)
                if suite == "pole":
                    row["delta"] = str(OFFSETS[frame])
                elif suite == "acoustic":
                    row["mach"] = str(Q(problem.mach))
                obj, cert, bounds, log = solve(plans[name], data, row)
                if suite == "wp11":
                    t = dict(zip(KEY, key))
                    t.update(method=name, order=order)
                    t["pass"] = repeat
                    t.update((k, float(log[k])) for k in MEASURE if k in log)
                    times.writerow(t)
                require(digest(*data) == fingerprint, "mutated input", key)
                if strict and prior and name == "legacy" and prior["method"] == system:
                    require(row.get("state_hash") == prior["state_sha256"],
                            "WP11 output changed", key)
                if suite == "pole" and row["status"] == "ok":
                    if fingerprint not in references:
                        references[fingerprint] = solve_reference(problem.shape, data)
                    ep, ef = exact_pole(data, obj, cert, bounds, references[fingerprint])
                    require(Q(ep) <= Q(row["blended_pressure_upper"]) and
                            Q(ef) <= Q(row["blended_flux_upper"]), "blended upper bound", key)
                    row.update(exact_p=ep, exact_f=ef)
                k = (*key, name)
                if not repeat:
                    require(k not in records, "duplicate case", k)
                    results.writerow(row)
                    records[k] = row
                else:
                    require(records[k] == row, "repetition changed numerics", k)
    print(suite, label, system, repeat + 1, flush=True)


def writer(f, fields):
    w = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
    w.writeheader()
    return w


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new directory")
    parser.add_argument("--portable", action="store_true")
    parser.add_argument("--strict", action="store_true", help="require archived WP11 input and stable state bits")
    parser.add_argument("--full", action="store_true", help="111 WP11 inputs, six counterbalanced passes, all stress inputs")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    with (BASE / "data/adaptive.csv").open() as f:
        candidates = list(csv.DictReader(f))
    anchors = {}
    for line in candidates:
        key = (line["case"], int(line["frame"]))
        if key not in anchors or line["method"] == "strip_dc":
            anchors[key] = line
    require(len(anchors) == 111 and CAP == 3000 and EPS == 1.e-9)
    records, references = {}, {}
    libs = {name: build(out / "build" / name, name, args.portable) for name in METHODS}
    integers = compile_adaptive(out / "build" / "verifier")
    passes = len(METHODS) if args.full else 1
    all_cases = CASES + HOLDOUT
    if not args.full:
        all_cases = tuple(p for p in all_cases if p.name in ("uniform", "tiny", "point", "oblique", "mist"))
    with (out / "results.csv").open("x", newline="") as f, (out / "times.csv").open("x", newline="") as g:
        results, times = writer(f, RESULT), writer(g, TIMER)

        def run(suite, p, frames, system="strip_dc", repeat=0):
            simulate(libs, integers, suite, p, system, frames, repeat,
                     records, results, times, references, anchors, args.strict)
            f.flush()
            g.flush()
        for r in range(passes):
            for p in all_cases:
                run("wp11", p, range(p.steps if args.full else 1), repeat=r)
        for p in sweep():
            if args.full or p.mach in (0., 1., 1024.):
                run("acoustic", p, range(p.steps if args.full else 1))
        for name in POLES:
            p = Pole(name)
            for mode in ("strip_dc", "full_dc"):
                run("pole", p, range(p.steps) if args.full else (0, 7, 20), system=mode)
    cxx = os.environ.get("CXX", "clang++")
    host = subprocess.check_output([cxx, "--version"], text=True).splitlines()[0]
    meta = dict(full=args.full, strict=args.strict, passes=passes, methods=METHODS,
                eps=EPS, cap=CAP, verifier_workers=8, order=SEED, python=platform.python_version(),
                numpy=np.__version__, scipy=scipy.__version__, compiler=host,
                fft="vDSP" if libs["legacy"].band_accelerate() else "radix2",
                hashes={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in (out/"results.csv", out/"times.csv", HERE/"cases.py",
                                  HERE/"variants.py", HERE/"measure.py", HERE/"response.diff", HERE/"scaled.diff")})
    (out / "run.json").write_text(json.dumps(meta, sort_keys=True, indent=2) + "\n")
    print(len(records), "records,", len(references), "independent rational systems")
    failures = [k for k, v in records.items() if v["status"] != "ok"
                and not (v["suite"] == "pole" and v["method"] == "legacy")]
    require(not failures, "unexpected solver failures", failures)


if __name__ == "__main__":
    main()
