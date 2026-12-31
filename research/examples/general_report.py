"""Balance a KASUMI observation table and emit a checkable rational example.

The survey module supplies outer intervals. The Lean output starts from the
displayed box and total slab. It checks consistency, the returned center, the
worst error of each component and the smallest possible common tolerance.
"""
import argparse
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

if __package__:
    from . import general
    from .general_certificate import render
else:
    import general
    from general_certificate import render


def from_survey(path, grid=None):
    """Use only the observation CSV and the requested target resolution."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "kasumi-cae"))
    try:
        from solvers.survey_archive import bundle, read
        from solvers.survey_exchange import parse
        from solvers.survey_grid import Grid
        from solvers.survey_inverse import EIGHT, DEFECTS
    finally:
        sys.path.pop(0)
    raw = read(path)
    mode, duration, target, data = parse(raw, Grid(*grid) if grid is not None else None)
    report, _ = bundle(raw, target)
    joint = report["joint"]
    if report["inconsistent"] or joint["kind"] != "compatible":
        raise ValueError("survey is inconsistent or compatibility is unresolved")

    # The published decimal interpretation is covered by impact_report.directed.
    # The numerical increment sums the last three channels. A flat thermal
    # measurement covers all five physical heats in the curved arc experiment.
    names = DEFECTS if mode == "stops" else EIGHT
    entries = joint["estimates"]
    if set(entries) != set(names):
        raise ValueError("survey channel set does not match acquisition mode")
    lo, hi = zip(*(tuple(Q(str(v)) for v in entries[k]["bounds"]) for k in names))
    if mode == "stops":
        total, delta = data["target"].value, data["target"].error
    else:
        left, right = (Q(str(v)) for v in report["increment"])
        total = data["flat"].value + (left + right) / 2
        delta = data["flat"].error + (right - left) / 2
    box = dict(lo=list(lo), hi=list(hi), guard=[k not in DEFECTS for k in names],
               total=total, delta=delta)
    result = general.reconstruct(**box)
    return dict(channels=names, mode=mode, duration=duration, grid=target.array(),
                scope="outward decimal box and measured sum slab",
                independent_sum=sum(Q(str(entries[k]["value"])) for k in names),
                report=box, result=result)


def request(args):
    if args.survey is not None:
        return from_survey(args.survey, args.grid)
    if args.grid:
        raise ValueError("--grid requires --survey")
    if args.demo:
        return general.demo()
    raw = json.load(sys.stdin, object_pairs_hook=general._unique)
    if not isinstance(raw, dict) or set(raw) - {"lo", "hi", "guard", "total", "delta"}:
        raise ValueError("expected a box, sign mask, total and optional delta")
    result = general.reconstruct(**raw)
    return dict(report=raw, result=result)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--demo", action="store_true", help="synthetic five plus three case")
    group.add_argument("--survey", type=Path, help="KASUMI arc observation CSV")
    cli.add_argument("--grid", nargs=3, type=int, metavar=("LAYERS", "STEPS", "SWEEPS"))
    cli.add_argument("--lean", action="store_true", help="print Lean source instead of JSON")
    args = cli.parse_args()
    try:
        record = request(args)
        print(render(record) if args.lean else json.dumps(record, indent=2, default=str))
    except (ValueError, TypeError, OSError, ArithmeticError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
