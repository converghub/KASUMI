"""Produce or independently recheck a spatial error and heat report."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

from .material_box import SCALE, TICKS
from .spatial import solve
from .spatial_enclosure import certify
from .spatial_view import render

STUDY = (
    *(
        (p, n, 2, Fraction(1, 32))
        for p, n in ((6, 8), (9, 8), (12, 8), (12, 32), (15, 32))
    ),
    (12, 16, 1, Fraction(1, 32)),
    (12, 16, Fraction(101, 100), Fraction(1, 32)),
    (12, 16, 20, Fraction(1, 1024)),
)


def report(cases):
    return {"scale": SCALE, "ticks": TICKS, "cases": cases}


def generate(parameters):
    return report([certify(solve(*case), *case) for case in parameters])


def canonical(data):
    return json.dumps(data, allow_nan=False, sort_keys=True, separators=(",", ":"))


def replay(data):
    """Discard all supplied bounds. Compare the entire rebuilt record."""
    if not data["cases"]:
        raise ValueError("empty case list")
    cases = [
        certify(
            c["knots"], c["degree"], c["steps"], Fraction(c["mach"]), Fraction(c["end"])
        )
        for c in data["cases"]
    ]
    if canonical(report(cases)) != canonical(data):
        raise ValueError("spatial record differs from recomputed bounds")
    return report(cases)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--study", action="store_true")
    mode.add_argument("--verify", type=Path)
    cli.add_argument("--out", type=Path)
    cli.add_argument("--degree", type=int)
    cli.add_argument("--steps", type=int)
    cli.add_argument("--mach", type=Fraction)
    cli.add_argument("--end", type=Fraction)
    args = cli.parse_args()
    chosen = (args.degree, args.steps, args.mach, args.end)
    if (args.verify or args.study) and any(v is not None for v in chosen):
        cli.error("choose either a single run, --study or --verify")
    if not args.out and not args.verify:
        cli.error("use --out DIRECTORY to save both files")
    try:
        if args.verify:
            data = replay(json.loads(args.verify.read_text(encoding="utf-8")))
        else:
            params = tuple(
                v if v is not None else default
                for v, default in zip(chosen, STUDY[4], strict=True)
            )
            data = generate(STUDY if args.study else [params])
        if args.out:
            args.out.mkdir(parents=True, exist_ok=True)
            (args.out / "spatial.json").write_text(
                canonical(data) + "\n", encoding="utf-8"
            )
            (args.out / "spatial.html").write_text(render(data), encoding="utf-8")
    except (
        ArithmeticError,
        ValueError,
        KeyError,
        IndexError,
        TypeError,
        OSError,
    ) as exc:
        cli.error(str(exc))
    print(f"{len(data['cases'])} spatial enclosures checked")


if __name__ == "__main__":
    main()
