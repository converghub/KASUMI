"""Display the fixed-grid frame and evaluate conditional continuum intervals.

No reconstruction is inferred from the grid. Inputs to --widths are the
five rational upper bounds required by Grid.Transfer.from_archive, including
the centre discrepancies. Only a separate proof can justify these inputs.
"""
import argparse
import gzip
import hashlib
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from pathlib import Path

RECORD = Path(__file__).resolve().parents[1] / "records" / "grid_solution"
CHANNELS = ("shock", "drag", "fluid", "solid", "slip", "area", "time", "iteration")


def frame(step):
    data = gzip.decompress((RECORD / "coupled-grid.txt.gz").read_bytes())
    digest = hashlib.sha256(data).hexdigest()
    log = (RECORD / "replay.txt").read_text().splitlines()
    if f"Grid archive {digest} coupled-grid.txt" not in log:
        raise ValueError("transcript does not match the recorded replay")
    lines = data.splitlines()
    if lines[0] != b"KASUMI-GRID 4":
        raise ValueError("unrecognized archive")
    steps = int(lines[1].split()[1])
    if not 0 <= step <= steps:
        raise ValueError(f"step must be in [0, {steps}]")
    row = tuple(map(Fraction, lines[-steps-1+step].decode().split()))
    if len(row) != 42 or sum(row[:5]) != row[16] or sum(row[:8]) != row[18]:
        raise ValueError("invalid ledger")
    return row[:8], row[8:16]


def exported(bars, widths):
    """Grid.Transfer.exported, with exact subtraction before any rounding."""
    if len(bars) != 8 or len(widths) != 5:
        raise ValueError("expected eight grid widths and five continuum widths")
    if min(*bars, *widths) < 0 or bars[6] < bars[7]:
        raise ValueError("inconsistent or negative width")
    return (*widths, bars[6] - bars[7] + sum(widths), bars[6], bars[7])


def decimal(q, rounding):
    with localcontext() as ctx:
        ctx.rounding = rounding
        return format(Decimal(q.numerator) / q.denominator, ".9E") if q else "0"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--step", type=int, default=96)
    parser.add_argument("--widths", type=Fraction, nargs=5, metavar=tuple(CHANNELS[:5]),
                        help="hypothetical continuum widths in shock, drag, fluid, solid, slip order")
    args = parser.parse_args()
    try:
        values, bars = frame(args.step)
        radii = bars if args.widths is None else exported(bars, args.widths)
    except ValueError as error:
        parser.error(str(error))
    if args.widths is None:
        print("Fixed grid only. Continuum widths have not been supplied.")
    else:
        print("Conditional continuum intervals. Reconstruction hypotheses and widths are unverified.")
    print(f"Step {args.step}. Endpoints rounded outwards.")
    for i, (key, value, radius) in enumerate(zip(CHANNELS, values, radii, strict=True)):
        # Only the discrete shock term has the archived one-sided rounding rule.
        lo = value if i == 0 and args.widths is None else value - radius
        print(f"{key:10} [{decimal(lo, ROUND_FLOOR)}, {decimal(value + radius, ROUND_CEILING)}]")
    threshold = values[5] - (bars[6] - bars[7])
    if threshold > 0:
        print("With all transfer hypotheses, a sufficient condition for a positive area term is")
        print("sum of the five continuum widths <", decimal(threshold, ROUND_FLOOR))


if __name__ == "__main__":
    main()
