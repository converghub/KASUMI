#!/usr/bin/env python3
"""Stage the frozen pressure benchmark outside the source tree.

The short run checks the portable fixtures. --full also requires the native
numerical environment used for the archived Band runs. No tolerance is changed.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--out", type=Path, help="new directory for code, logs, arrays and measurements")
    opts = parser.parse_args()
    if opts.out is None:
        parent = HERE.parents[1] / "build" / "pressure-correction"
        parent.mkdir(exist_ok=True, parents=True)
        work = Path(tempfile.mkdtemp(prefix="grid-", dir=parent))
    else:
        work = opts.out.resolve()
        work.mkdir(parents=True)
    print("Working directory", work, flush=True)
    for src in (HERE / "grid").iterdir():
        if src.suffix in (".py", ".cpp", ".hpp"):
            shutil.copyfile(src, work / src.name)
    shutil.copyfile(__file__, work / "run_grid.py")
    archive = work / "build/band"
    archive.mkdir(parents=True)
    for name in ("band.csv", "certificates.csv", "signed_work.csv"):
        # Restore the original CSV dialect for byte-level historical validation.
        raw = (DATA / name).read_text(encoding="utf-8").replace("\n", "\r\n").encode()
        (archive / ("pressure.csv" if name == "band.csv" else name)).write_bytes(raw)
    meta = json.loads((DATA / "configuration.json").read_text())
    files = [(work / key, value) for key, value in meta["sha256"].items()]
    files.append((archive / "pressure.csv", meta["pressure_archive"]))
    for src, expected in files:
        if hashlib.sha256(src.read_bytes()).hexdigest() != expected:
            raise ValueError(f"Source or reference table changed at {src}")
    dst = work / "run"
    for part in ("audit", "benchmark", "validation", "replay"):
        (dst / part).mkdir(parents=True)
    env = os.environ.copy()
    for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        env[key] = "1"

    def run(log, command):
        path = dst / log
        print(path.relative_to(work), flush=True)
        with path.open("x") as f:
            subprocess.run(command, cwd=work, env=env, stdout=f, stderr=subprocess.STDOUT, check=True)

    def driver(log, module, *args):
        run(log, [sys.executable, "-B", "cascade_adaptive_" + module + ".py", *args])

    valid = dst / "validation"
    driver("validation/tests.log", "test", valid)
    driver("validation/solve.log", "certify", valid, "--input", valid / "continuous.npz",
           "--width", "4", "--save", valid / "standalone.npz")
    driver("validation/verify.log", "certify", valid, "--verify", valid / "standalone.npz",
           "--original", valid / "continuous.npz", "--workers", "1", "--controls")
    if opts.full:
        driver("audit/failures.log", "failures", dst / "audit")
        run("validation/compile.log", [env.get("CXX", "clang++"), "-std=c++17", "-O1", "-g",
            "-pthread", "-ffp-contract=off", "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all", "cascade_adaptive_sanitize.cpp", "-o", valid / "sanitize"])
        run("validation/sanitizer.log", [valid / "sanitize"])
    driver("benchmark/pipeline.log", "bench", dst / "benchmark", *([] if opts.full else ["--smoke"]))
    if opts.full:
        driver("replay/check.log", "check", dst)
    print("Passed", "full" if opts.full else "short", "grid tests in", dst)


if __name__ == "__main__":
    main()
