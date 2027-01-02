"""Prove all final numerical screens from the 117-case study in Lean core.

Python is trusted for the CSV-to-case mapping and conversion of canonical
binary64 repr strings and integers to exact ratios. The study supplies the
measurements, units and thresholds. Lean checks the ratios and inequalities,
not the simulation, the choice of thresholds or the upstream extraction.
"""

import argparse
import csv
import hashlib
import io
import json
import math
import subprocess
from pathlib import Path

HEADER = ["group", "case", "attempt", "check", "unit", "observed", "relation", "limit"]
DIRECTIONS = {"<=": ".le", ">=": ".ge"}

PREAMBLE = """namespace Kasumi.Refined

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Direction where | le | ge

structure Reading where
  label : String
  unit : String
  observedNum : Int
  observedDen : Int
  relation : Direction
  limitNum : Int
  limitDen : Int

def passes (r : Reading) : Prop :=
  0 < r.observedDen ∧ 0 < r.limitDen ∧
  match r.relation with
  | .le => r.observedNum * r.limitDen ≤ r.limitNum * r.observedDen
  | .ge => r.observedNum * r.limitDen ≥ r.limitNum * r.observedDen

instance (r : Reading) : Decidable (passes r) := by
  unfold passes
  cases r.relation <;> infer_instance

structure Trial where
  group : String
  name : String
  attempt : Nat
  checks : List Reading

def cases : List Trial := [
"""

PROOF = """]

theorem verified :
    cases.length = 117 ∧
    (cases.map (fun c => (c.group, c.name))).Nodup ∧
    (cases.filter (fun c => c.attempt == 0)).length = 73 ∧
    (cases.filter (fun c => c.attempt > 0)).length = 44 ∧
    (cases.map (fun c => c.checks.length)).sum = 1318 ∧
    ∀ c ∈ cases, c.checks.isEmpty = false ∧ ∀ r ∈ c.checks, passes r := by
  decide +kernel

end Kasumi.Refined

#print axioms Kasumi.Refined.verified
"""


def ratio(token):
    # Keep integers exact even beyond 2**53. Reject spellings that silently
    # round to a different repr, including underflow to 0.0.
    value = int(token) if token.removeprefix("-").isdecimal() else float(token)
    if repr(value) != token or (isinstance(value, float) and not math.isfinite(value)):
        raise ValueError(f"expected a finite binary64 repr or integer: {token!r}")
    return value.as_integer_ratio()


def quoted(text):
    if not text.isprintable():
        raise ValueError(f"unexpected control character in {text!r}")
    return json.dumps(text, ensure_ascii=False)


def encode(data):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    if next(rows, None) != HEADER:
        raise ValueError("unexpected verdict columns")
    cases = {}
    for group, name, attempt, label, unit, observed, op, limit in rows:
        if not all(s.strip() for s in (group, name, label)) or op not in DIRECTIONS:
            raise ValueError(f"invalid verdict on line {rows.line_num}")
        index = int(attempt)
        if index < 0 or str(index) != attempt:
            raise ValueError(f"invalid attempt on line {rows.line_num}")
        previous, checks = cases.setdefault((group, name), (index, {}))
        if previous != index or label in checks:
            raise ValueError(
                f"mixed attempts or duplicate check on line {rows.line_num}"
            )
        a, b = ratio(observed)
        c, d = ratio(limit)
        checks[label] = (
            f"⟨{quoted(label)}, {quoted(unit)}, {a}, {b}, {DIRECTIONS[op]}, {c}, {d}⟩"
        )

    trials = []
    for (group, name), (index, checks) in cases.items():
        readings = ",\n    ".join(checks.values())
        trials.append(
            f"  ⟨{quoted(group)}, {quoted(name)}, {index}, [\n    {readings}]⟩"
        )
    digest = hashlib.sha256(data).hexdigest()
    return f"-- CSV SHA-256 {digest}\n" + PREAMBLE + ",\n".join(trials) + PROOF


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    if args.out.suffix != ".lean" or args.out.resolve() == args.csv.resolve():
        parser.error("supply a separate .lean output file")
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not version.startswith("Lean (version 4.19.0,"):
        raise SystemExit(f"expected Lean 4.19.0, got {version.strip()}")
    source = encode(args.csv.read_bytes())
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(source, encoding="utf-8")
    result = subprocess.run(
        ["lean", "--trust=0", "-DwarningAsError=true", args.out.resolve()],
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    expected = "'Kasumi.Refined.verified' does not depend on any axioms"
    if result.returncode or result.stdout.strip() != expected:
        raise SystemExit(f"Lean verification failed\n{result.stdout[:2000]}")
    print(expected)
    print("117 cases (73 initial, 44 retried), 1318 inequalities verified")


if __name__ == "__main__":
    main()
