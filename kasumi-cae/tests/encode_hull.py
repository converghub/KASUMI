"""Round-trip the seven checked posterior certificates through the CSV path."""

from fractions import Fraction as Q
from pathlib import Path

from solvers.survey_archive import bundle
from solvers.survey_exchange import HEADER, table
from solvers.survey_grid import Grid, replays
from tests.test_survey import study

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT.parent / "research" / "proofs" / "formal"


def cases():
    for name in ("Noisy", "Reject"):
        yield name, (ROOT / "examples" / f"arc-{name.lower()}.csv").read_bytes(), None
    s = study(5)
    for mode in ("thermal", "mixed"):
        yield mode.capitalize(), s["tables"][mode].encode(), Grid(*s["grid"])
    exact = s["tables"]["stops"].encode().splitlines()
    exact = [exact[0], *(line.rsplit(b",", 1)[0] + b",0" for line in exact[1:])]
    yield "Uncertain", b"\n".join(exact) + b"\n", None
    short = study(
        shock_mach=1.0000000000000002,
        duration=1e-14,
        layers=10**6,
        steps=10**6,
        sweeps=32,
        thermal_noise=0,
        output_noise=0,
    )
    yield "Short", short["tables"]["stops"].encode(), None
    long = table(
        HEADER,
        [
            ("flat", 100, "", "", "", 8, 100),
            ("wide", 100, "", "", "", 20, 100),
            *(
                (name, 100, *d.array(), 0, 100)
                for name, d in zip(
                    ("run", "hold", "replay"), replays(Q(100)), strict=True
                )
            ),
        ],
    )
    yield "Long", long, Grid(10**6, 10**6, 32)


def generate():
    for name, raw, d in cases():
        _, files = bundle(raw, d)
        yield FORMAL / f"ImpactHull{name}.lean", files["Proof.lean"]


if __name__ == "__main__":
    checked = 0
    for path, proof in generate():
        if proof != path.read_bytes():
            raise SystemExit(f"Joint observation certificate changed: {path.name}")
        checked += 1
    if checked != 7:
        raise SystemExit(f"Expected 7 observation checks, got {checked}")
    print(f"Compared {checked} Lean joint observation certificates")
