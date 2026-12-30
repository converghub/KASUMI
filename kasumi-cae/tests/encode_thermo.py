"""Regenerate the checked caloric modules in memory, compare every byte."""

from pathlib import Path

from solvers.thermo_archive import analyze

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT.parent / "research" / "proofs" / "formal"
CASES = {
    "Planes": ("planes", "", "0"),
    "Lens": ("lens", "1", "0"),
    "Sensor": ("sensor", "1", "3"),
    "Double": ("double", "1", "3"),
    "Blocked": ("sensor", "1", "4"),
    "Touch": ("sensor", "", "16/3"),
    "Known": ("known", "1", "0"),
    "Conflict": ("known", "", "1"),
}


def generate():
    for key, (table, t, q) in CASES.items():
        data = (ROOT / "examples" / f"thermo-{table}.csv").read_text(encoding="utf-8")
        _, files = analyze({"table": data, "t": t, "temperature": q})
        yield FORMAL / f"ImpactCase{key}.lean", files["Proof.lean"]


if __name__ == "__main__":
    for path, raw in generate():
        if path.read_bytes() != raw:
            raise SystemExit(f"Thermodynamic certificate changed: {path.name}")
    print(f"Compared {len(CASES)} Lean certificates")
