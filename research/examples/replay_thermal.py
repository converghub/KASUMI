"""Turn the rational outputs of thermal.py or thermal_fit.py into Lean theorems.

After verify.py thermal --keep, run this file without arguments for four
paper examples or pass the JSON files containing the certificates. Inspect
the printed path for the precise theorem statements including input data.
The generated source, not a claim about the producer, is checked by Lean.
"""
import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import thermal
import thermal_fit

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from run import artifact
from verify import HERE, PROOFS, PIN


TEMPLATE = Path(__file__).with_name("thermal.lean.in")


def examples():
    xs, z, eps = ["3/4", "1/2"], "1/4", ["1/100"] * 2
    return [thermal.solve(xs, z), thermal.solve(xs, z, eps),
            thermal_fit.solve(xs, z, ["17/32", "23/28"], eps),
            thermal_fit.solve(xs, z, ["1/2", "9/16"], eps)]


def check_fields(d):
    # Validate the entire schema before rendering. No raw text from the
    # input becomes Lean source, even after validation.
    if not isinstance(d, dict):
        raise ValueError("expected a JSON object")
    base = d["samples"], d["target"]
    if "status" in d:
        thermal_fit.verify(*base, d["readings"], d["noise"], d["modes"], d)
    else:
        thermal.verify(*base, d["noise"], d["modes"], d)


def parse(text):
    def unique(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError("duplicate JSON field")
        return obj

    return json.loads(text, object_pairs_hook=unique)


def scalar(value):
    q = Fraction(value)
    return f"({q.numerator}/{q.denominator})"


def vector(values):
    return "![" + ",".join(map(scalar, values)) + "]"


def declaration(number, d):
    n, m = int(d["modes"]), len(d["samples"])
    xs = f"(m:={m}) {n} {vector(d['samples'])} {vector(d['noise'])}"
    if d.get("status") == "infeasible":
        goal = f"Incompatible {xs} {vector(d['readings'])} {scalar(d['margin'])}"
        reason = f"incompatible {vector(d['separator'])}"
    else:
        interval = " ".join(map(scalar, [d["target"], *d["interval"], d["radius"]]))
        if "status" in d:
            goal = f"Compatible {xs} {vector(d['readings'])} {interval} {scalar(d['midpoint'])}"
            lo, hi = d["lower"], d["upper"]
            reason = (f"compatible {vector(hi['p'])} {vector(lo['p'])} "
                      f"{vector(hi['b'])} {vector(lo['b'])}")
        else:
            goal = f"Optimal {xs} {vector(d['y'])} {interval} {scalar(d['a'])} {vector(d['b'])}"
            reason = f"certify {vector(d['p'])} {vector(d['q'])}"
    split = "" if d.get("status") == "infeasible" else "\n  all_goals try unfold Prob; constructor"
    return f"""
theorem example_{number} : {goal} := by
  apply {reason}{split}
  all_goals try intro i; fin_cases i
  all_goals norm_num [abs_le,abs_div,slack,dot,row,Fin.sum_univ_succ,Fin.succ,
    Matrix.cons_val,Fin.val_zero,Fin.val_one]
#print axioms ThermalExample.example_{number}
"""


def replay(cases):
    if not cases:
        raise ValueError("empty run")
    for data in cases:
        check_fields(data)
    out = artifact("thermal", ["ThermalMain"])
    gate = Path(os.environ.get("MATHLIB_PROJECT", PROOFS)).resolve()
    rev = subprocess.check_output(["git", "-C", gate/".lake/packages/mathlib",
                                   "rev-parse", "HEAD"], text=True).strip()
    if rev != PIN:
        raise ValueError("use mathlib " + PIN)
    folder = Path(tempfile.mkdtemp(dir=HERE/"build", prefix="heat-replay-"))
    source = folder/"Instances.lean"
    source.write_text(TEMPLATE.read_text() +
                      "".join(declaration(j, d) for j, d in enumerate(cases)) +
                      "\nend ThermalExample\n")
    print(source, flush=True)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    cmd = ["lake", "env", "bash", "-eu", "-c",
           'export LEAN_PATH="$1:$2:$LEAN_PATH"\n'
           'exec lean -s65536 --trust=0 -j2 -DwarningAsError=true "$3"',
           "certificates", str(out), str(HERE/"build"/("mathlib-" + PIN)), str(source)]
    job = subprocess.run(cmd, env=env, cwd=gate, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    (folder/"result.log").write_text(job.stdout)
    print(job.stdout, end="")
    job.check_returncode()
    for j in range(len(cases)):
        match = re.search(rf"^'ThermalExample\.example_{j}' depends on axioms: \[([^]]+)\]",
                          job.stdout, re.MULTILINE)
        if not match or set(match[1].split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"missing or unexpected axioms for example {j}")
    print("Verified", len(cases), "PDE certificates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="*")
    args = parser.parse_args()
    try:
        replay([parse(p.read_text()) for p in args.files] if args.files else examples())
    except (KeyError, TypeError, ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
