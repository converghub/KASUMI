#!/usr/bin/env python3
"""Check that both CLI outputs reproduce exactly the proof source audited by verify.py."""
from fractions import Fraction as Q
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
UNIT = "InteractionEvidence"
TEMPLATE = ROOT/"cascade_interaction_evidence.lean.in"
CLI = ROOT/"cascade_interaction.py"


def values(raw):
    a, b = raw["pressureExcess"]
    u, v = raw["signedIntervals"]
    radius, top = raw["minimaxRadiusEnclosure"]
    if a[0] != a[1] or v[0] != v[1] or radius != top or not raw["consistent"]:
        raise ArithmeticError("unexpected example topology")
    out = dict(raw["estimates"])
    for k in ("computed", "signedEstimate", "roundingAllowance", "jointUpper", "absoluteMaximum"):
        out[k] = raw[k]
    out.update(left=a[0], low=b[0], high=b[1], Start=u[0], Stop=u[1], Point=v[0],
               Mid=raw["signedEstimate"], radius=radius)
    return {k: "(" + str(Q(v)) + ")" for k, v in out.items()}


def generate(out):
    reports = {}
    for key, flag in (("one", "--example"), ("twin", "--blind-example")):
        raw = subprocess.check_output([sys.executable, "-B", CLI, flag], text=True)
        (out/(key+".json")).write_text(raw)
        reports[key] = values(json.loads(raw))
    text = re.sub(r"@(one|twin)\.(\w+)@", lambda m: reports[m[1]][m[2]], TEMPLATE.read_text())
    if "@" in text:
        raise RuntimeError("unresolved parameter")
    path = out/(UNIT+".lean")
    path.write_text(text)
    return path


def check():
    target = ROOT.parents[1]/"proofs"/"formal"/(UNIT+".lean")
    with TemporaryDirectory() as base:
        source = generate(Path(base)).read_text()
        text = "\n".join(x.rstrip() for x in source.splitlines()).rstrip()+"\n"
        if target.read_text() != text:
            raise ArithmeticError("changed proof source or example output")
    print("InteractionEvidence.lean matches both live CLI examples")


if __name__ == "__main__":
    check()
