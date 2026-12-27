#!/usr/bin/env python3
"""Retest all 578 policy/input pairs in four further interleavings.

The first measured run comes from run_grid.py --full. Archival data and setup
are checked first. The extra runs use the same native code, tolerance, budget
and tests. The output retains all original rows plus a compact timing extract.
"""
import argparse
import csv
import json
import os
from pathlib import Path
import shutil
import sys

from check import DATA, HERE, index, pressure, require, rows

KEYS = ("case", "frame", "policy")
TIMES = ("selected_ms", "certified_ms", "total_ms", "cpu_ms")
SEEDS = range(59138, 59143)


def check_pairs(reference, path, seed, table):
    measured = index(rows(path / "pressure.csv"), *KEYS)
    require(set(measured) == set(reference), "missing observations", seed)
    for k, r in reference.items():
        row = measured[k]
        for field in r:
            if not field.endswith("_ms") and (field != "order" or seed == SEEDS.start):
                require(row[field] == r[field], "measurement differs", seed, k, field)
        table.writerow([seed, *k, row["order"], *(row[t] for t in TIMES)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="run/ directory from run_grid.py --full")
    args = parser.parse_args()
    base = args.run.resolve()
    for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        os.environ[k] = "1"
    reference = pressure()
    require((base / "manifest.json").is_file(), "complete run_grid.py --full first")
    root = base.parent
    for p in (HERE / "grid").iterdir():
        if p.suffix in (".py", ".cpp", ".hpp"):
            require((root / p.name).read_bytes() == p.read_bytes(), "staged code changed", p)
    sys.path.insert(0, str(root))
    import numpy as np
    from cascade_adaptive_bench import (CASES, HOLDOUT, compile_lib, compile_adaptive,
                                       compile_work, prior_rows, simulate, tables)
    from cascade_adaptive_check import gate
    gate(base)
    out = root / "repetitions"
    out.mkdir()
    with (out / "times.csv").open("x", newline="") as stream:
        table = csv.writer(stream, lineterminator="\n")
        table.writerow(["seed", *KEYS, "order", *TIMES])
        for seed in SEEDS:
            if seed == SEEDS.start:
                check_pairs(reference, base / "benchmark", seed, table)
                continue
            sub = out / str(seed)
            dest = sub / "benchmark"
            dest.mkdir(parents=True)
            (sub / "audit").mkdir()
            shutil.copyfile(base / "audit/failure_audit.csv", sub / "audit/failure_audit.csv")
            config = json.loads((base / "benchmark/configuration.json").read_text())
            config["random_order_seed"] = seed
            require(config["sha256"] == json.loads((DATA / "configuration.json").read_text())["sha256"], seed)
            (dest / "configuration.json").write_text(json.dumps(config, indent=2) + "\n")
            lib, ints, work = compile_lib(dest), compile_adaptive(dest), compile_work(dest)
            rng = np.random.default_rng(seed)
            prior = prior_rows()
            with (dest / "pressure.jsonl").open("x") as log:
                for suite, cases in (("original", CASES), ("holdout", HOLDOUT)):
                    for case in cases:
                        simulate(case, suite, lib, ints, work, prior, log, rng)
            tables(dest)
            gate(sub)
            check_pairs(reference, dest, seed, table)
            stream.flush()
            print("Matched every non-timing field except interleaving order", seed, flush=True)
    print("Timing extract", out / "times.csv")


if __name__ == "__main__":
    main()
