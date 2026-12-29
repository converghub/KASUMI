"""Check the two thermal histories in free.html with independent moment weights."""
import json
import re
import subprocess
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from math import prod
from pathlib import Path


def decimal(x):
    return D(x.numerator) / D(x.denominator)


def main():
    xs = [Q(1, 4), Q(1, 2), 1 - Q(1, 2**16), 1 - Q(1, 2**64)]
    w = [1 / prod(x-y for y in xs if x != y) for x in xs]
    w = [v / sum(w[1::2]) for v in w]
    if any(sum(v * x**k for x, v in zip(xs, w)) != 0 for k in range(3)):
        raise AssertionError("expected unit mass and two matched moments")
    src = Path(__file__).with_name("late_pair.lean").read_text()
    for name, val in (("a", -w[0]), ("b", w[1])):
        q = re.search(r"^def " + name + r" : ℝ := (\d+/\d+)$", src, re.MULTILINE)
        if not q or Q(q[1]) != val:
            raise AssertionError("the Lean instance and barycentric weights differ")
    html = Path(__file__).with_name("free.html").read_text()
    code = html.split('<script id="calculation">')[1].split("</script>")[0]
    program = """
const times = [...Array.from({length:401}, (_, i)=>i/100),
               ...Array.from({length:1441}, (_, i)=>2**(i/20))];
console.log(JSON.stringify(times.map(t=>{
  const [a,b]=values(t);
  return [t,a,b,distance(t,a,b)];
})));
"""
    rows = json.loads(subprocess.check_output(["node", "-e", code+program], text=True))
    if len(rows) != 1842:
        raise AssertionError("missing samples")
    with localcontext() as ctx:
        ctx.prec = 75
        logs = [decimal(x).ln() for x in xs]
        for t, a, b, gap in rows:
            parts = [decimal(abs(v)) * (z * D(t)).exp() for v, z in zip(w, logs)]
            rem_a, rem_b = parts[0]+parts[2], parts[1]+parts[3]
            ref = (1-rem_a, 1-rem_b, abs(rem_a-rem_b))
            if max(abs(D(u)-v) for u, v in zip([a, b, gap], ref)) > D("2e-15"):
                raise AssertionError((t, a, b, gap, ref))
            if t in (0, 1, 2) and gap != 0:
                raise AssertionError("exact match lost")
            if 2**32 <= t <= 2**48 and not a-b > 0.9998:
                raise AssertionError("window gap")
            if t > 2**69 and not 0 < gap < 1e-8:
                raise AssertionError("lost small late-time residual")
    print("PASS: exact moment weights and", len(rows), "demo samples against 75-digit arithmetic")


if __name__ == "__main__":
    main()
