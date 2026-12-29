"""Compare the offline demo's integer arithmetic with the Fraction checker.

Uses Node.js and the Python standard library only. The script extracts
the bundled arithmetic from thermal.html, without running the browser UI.
"""
from fractions import Fraction
import json
from pathlib import Path
from random import Random
import subprocess

import thermal


def main():
    page = Path(__file__).with_name("thermal.html").read_text()
    code = page.split('<script id="calculation">')[1].split("</script>")[0]
    rng = Random(2208)
    cases = [([25, 50], 75, None)]
    for m in range(7):
        for _ in range(10):
            nodes = rng.sample(range(1, 100), m + 1)
            points, extra = sorted(nodes[:-1]), nodes[-1]
            for target in (0, 99, rng.randrange(100), nodes[0]):
                cases.extend((points, target, e) for e in (None, extra))
    command = """
const cases=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
console.log(JSON.stringify(cases.map(c=>experiment(...c).proof)));
"""
    result = subprocess.check_output(["node", "-e", code + command],
                                     input=json.dumps(cases), text=True)
    proofs = json.loads(result)
    if len(proofs) != len(cases):
        raise AssertionError("missing results")
    for (points, target, extra), proof in zip(cases, proofs):
        xs = [Fraction(100-s, 100) for s in points + ([] if extra is None else [extra])]
        thermal.verify(xs, Fraction(100-target, 100), None, len(points)+2, proof)
        if extra is not None and proof["radius"] != "0":
            raise AssertionError("an extra distinct sample must suffice")
    if proofs[0] != thermal.solve(["3/4", "1/2"], "1/4"):
        raise AssertionError("default demo differs from the paper")
    print("PASS:", len(cases), "browser certificates checked by exact arithmetic")


if __name__ == "__main__":
    main()
