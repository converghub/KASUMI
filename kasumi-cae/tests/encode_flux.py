"""Exact input matrix linking CLI, archive and audited Lean modules."""

from pathlib import Path

from solvers.cubic_archive import analyze

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT.parent / "research" / "proofs" / "formal"
CASES = {
    "Air": ("7/5", "2", None, 32),
    "Rational": ("2", "4", "2/3", 0),
    "Excluded": ("2", "4", "0." + "6" * 36, 32),
    "Indeterminate": ("3", "2", "52/75", 32),
    "Weak": ("7/5", "1." + "0" * 58 + "1", None, 32),
    "Strong": ("1." + "0" * 58 + "1", "1e60", None, 256),
    "Open": ("3", None, None, 0),
    "Endpoint": ("3", None, "1", 32),
    "Inverse": ("7/5", None, "3/10", 32),
    "Algebraic": ("2", None, "3/8", 32),
    "NearLimit": ("3", None, "0." + "9" * 60, 256),
}


def generate():
    for key, (g, mach, heat, terms) in CASES.items():
        _, files = analyze(
            {
                "gamma": g,
                "rho": "1",
                "drop": "1",
                "mach": mach,
                "heat": heat,
                "terms": terms,
            }
        )
        yield FORMAL / f"ImpactFluxCase{key}.lean", files["Proof.lean"]


if __name__ == "__main__":
    for path, raw in generate():
        if path.read_bytes() != raw:
            raise SystemExit(f"Normal-shock certificate changed: {path.name}")
    print(f"Compared {len(CASES)} Lean normal-shock certificates")
