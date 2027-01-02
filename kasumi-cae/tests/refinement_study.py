"""Audit the archived 117 cases or recompute only the missed cases in a new directory."""

import argparse
import csv
import hashlib
import io
import json
from concurrent.futures import ProcessPoolExecutor
from itertools import chain
from pathlib import Path

import project as pr
import refinement as ref
from solvers import certify, shock, steady, water
from tests.lean_criteria import HEADER, encode

ROOT = pr.ROOT
EVIDENCE = ROOT / "evidence"
PUBLISHED = EVIDENCE / "refined"
CAPACITY = "local/cuboid-x5-4-0"
STEADY_FIELDS = ("mesh_attempts", "certificate", "recovered", "temperature_range")


def baseline():
    for group in ("steady", "local", "edges", "cad"):
        for path in sorted((EVIDENCE / group).glob("*.json")):
            yield path, f"{group}/{path.stem}", pr.load(path)
    for group, file in (("shock", "study.json"), ("water", "results.json")):
        path = EVIDENCE / group / file
        for name, doc in pr.load(path).items():
            yield path, f"{group}/{name}", doc


def inputs(key, params, cad):
    return {
        "model": key,
        "parameters": pr.checked(key, params),
        "geometry_sha256": pr.digest(ROOT / cad) if cad else None,
    }


def token(spec):
    data = json.dumps(spec, sort_keys=True, allow_nan=False).encode()
    return hashlib.sha256(data).hexdigest()


def solve(folder, spec, cad):
    folder.mkdir()
    key, p = spec["model"], spec["parameters"].copy()
    if cad:
        p["_geometry"] = str(ROOT / cad)
    print("solve", folder.name, key, flush=True)
    fields = ("checks", "metrics")

    def progress(*_):
        pass

    if key in steady.SPECS:
        result = steady.solve(key, p, folder, progress)
        certify.replay(folder)
        certify.replay(folder, moments=True)
        fields += STEADY_FIELDS
    else:
        result = {"shock": shock, "water": water}[key].solve(p, folder, progress)
    return {k: result[k] for k in fields}


def build(get_run):
    """Use exactly one report per distinct complete input. Keep intermediate failures."""
    records, runs, sources = {}, {}, {}
    output = io.StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(HEADER)
    errors = missed = comparisons = 0
    for path, name, original in baseline():
        sources[str(path.relative_to(ROOT))] = pr.digest(path)
        group, case = name.split("/")
        if name in records:
            raise ValueError(f"duplicate input {name}")
        key, cad = original.get("model", group), original.get("geometry")
        p = pr.checked(key, original["parameters"])
        trials = records[name] = []
        options = ref.candidates(key, p)
        if "error" in original:
            if name != CAPACITY or "格子が大きすぎます" not in original["error"]:
                raise ValueError(f"unrecognised error {name}")
            errors += 1
            # The failed mesh had no force measurements. Use its physical twin
            # to fix all criteria before retrying the original mesh request.
            reference = pr.load(EVIDENCE / "steady" / "cuboid-4-0.json")
            if p | {"surface_refine": 1.0} != reference["parameters"]:
                raise ValueError("different cuboid")
            rules = ref.criteria(key, reference)
            options = chain([{}], options)
            result = None
        else:
            rules = ref.criteria(key, original)
            result = original
            missed += int(not pr.summary(result)["passed"])

        while result is None or not pr.summary(result)["passed"]:
            change = next(options, None)
            if change is None:
                raise ValueError(f"{name} did not meet its targets")
            spec = inputs(key, p | change, cad)
            tag = token(spec)
            if tag not in runs:
                runs[tag] = {"input": spec, "output": get_run(tag, spec, cad)}
            result = runs[tag]["output"]
            current = ref.criteria(key, result)
            ref.require_preserved(rules, current)
            rules = current
            trials.append(
                {"override": change, "run": tag, "missed": pr.summary(result)["missed"]}
            )

        for label, value, op, limit, unit in result["checks"]:
            writer.writerow([group, case, len(trials), label, unit, value, op, limit])
            comparisons += 1

    counts = (
        len(records),
        missed,
        errors,
        sum(bool(v) for v in records.values()),
        comparisons,
    )
    if counts != (117, 43, 1, 44, 1318):
        raise ValueError(f"unexpected case coverage {counts}")
    ledger = {"original_sha256": sources, "cases": records, "runs": runs}
    return ledger, output.getvalue().encode()


def check(folder=PUBLISHED):
    saved = pr.load(folder / "results.json")
    expected, table = build(lambda tag, *_: saved["runs"][tag]["output"])
    if saved != expected or table != (folder / "verdicts.csv").read_bytes():
        raise ValueError("input, retry history or final table mismatch")
    if folder == PUBLISHED:
        # Pin the failed intermediates, uncensored metrics and source list too.
        names = ("results.json", "sources.json", "verdicts.csv", "verdicts.lean")
        hashes = "".join(f"{pr.digest(folder / name)}  {name}\n" for name in names)
        if hashes != (folder / "SHA256SUMS").read_text(encoding="ascii"):
            raise ValueError("archived study checksum mismatch")
        if encode(table).encode() != (folder / "verdicts.lean").read_bytes():
            raise ValueError("the Lean input differs from the numerical table")
    used = [a for trials in saved["cases"].values() for a in trials]
    finals = {trials[-1]["run"] for trials in saved["cases"].values() if trials}
    print(
        f"117 passed (73 initial, 43 missed + 1 capacity retried), {len(used)} attempts, "
        f"{len(saved['runs'])} distinct inputs, {len(finals)} distinct final retries, 1318 checks"
    )


def rebuild(folder, jobs):
    if jobs == 1:
        return build(lambda tag, spec, cad: solve(folder / tag, spec, cad))

    # Pre-schedule only verified, complete inputs from the published policy.
    # Never share solver state across processes. Keep Metal runs serial.
    schedule = {}
    saved = pr.load(PUBLISHED / "results.json")

    def plan(tag, spec, cad):
        schedule[tag] = (folder / tag, spec, cad)
        return saved["runs"][tag]["output"]

    if build(plan)[0] != saved:
        raise ValueError("published trial sequence is inconsistent")
    with ProcessPoolExecutor(jobs - 1) as pool:
        future = {
            tag: pool.submit(solve, *args)
            for tag, args in schedule.items()
            if args[1]["model"] != "water"
        }
        results = {
            tag: solve(*args) for tag, args in schedule.items() if tag not in future
        }
        results.update((tag, task.result()) for tag, task in future.items())

    def measured(tag, spec, cad):
        if tag not in results:
            return solve(folder / tag, spec, cad)
        return results[tag]

    # Re-evaluate every decision from actual solver outputs.
    return build(measured)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true")
    action.add_argument(
        "--rebuild", type=Path, help="fresh directory for all recomputed trials"
    )
    parser.add_argument("--jobs", type=int, default=1, help="parallelism for --rebuild")
    args = parser.parse_args()
    if args.jobs < 1 or (args.jobs != 1 and not args.rebuild):
        parser.error("--jobs needs --rebuild and a positive integer")
    if args.rebuild is None:
        check()
        return
    folder = args.rebuild.resolve()
    folder.mkdir(parents=True)
    sources = pr.source_info()
    ledger, table = rebuild(folder, args.jobs)
    if sources != pr.source_info():
        raise ValueError("sources changed during replay")
    pr.store(folder / "results.json", ledger)
    pr.store(folder / "sources.json", sources)
    (folder / "verdicts.csv").write_bytes(table)
    check(folder)


if __name__ == "__main__":
    main()
