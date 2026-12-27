#!/usr/bin/env python3
"""Check the local HTML against the rational calculation in an isolated Chromium profile."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from cascade_interaction import report, BLIND_EXAMPLE


ROOT = Path(__file__).resolve().parent
CHECKS = """<script>
const rows = EXAMPLES;
function verify(k) {
  const keysToCompare = ['gain','radius','support'];
  for (const [i,key] of keysToCompare.entries()) if (node(key).textContent !== rows[k][i])
    throw Error(key+" mismatch at "+k);
  if((node("second").style.display === "none") !== (k < 16)) throw Error("visibility mismatch "+k);
  if (Number(node("now").getAttribute("cx")) !== 65 + 344*k/128 ||
      Number(node("now").getAttribute("cy")) !== 170 - (k < 16 ? 0 : 136*k/128) ||
      Number(node("end").getAttribute("cx")) !== 30 + 374*k/128)
    throw Error("marker coordinates at "+k);
  if(document.documentElement.scrollWidth > window.innerWidth) throw Error("horizontal layout "+k);
}
for(let k=0;k<rows.length;++k) {
  node("bar").value=k;
  node("bar").dispatchEvent(new Event("input"));
  verify(k);
}
for (const b of keys) {b.click();verify(+b.dataset.k);if(b.getAttribute("aria-pressed")!=="true") throw Error("preset");}
document.body.dataset.checked = rows.length+'-slider-'+keys.length+'-buttons';
</script>"""


def expected(k):
    gain = 1+Q(k, 704)
    data = dict(BLIND_EXAMPLE, exposure=dict(min=Q(1, 112)/gain, max=Q(1, 112)))
    result = report(data)
    radius, high = result["minimaxRadiusEnclosure"]
    if radius != high or result["pressureExcess"][0] != ["4", "4"]:
        raise ArithmeticError("unexpected endpoint support")
    parts = result["pressureExcess"]
    if len(parts) == 1:
        support = "{4}"
    else:
        (a, d), = parts[1:]
        support = "{4, "+d+"}" if a == d else "{4} ∪ ["+a+", "+d+"]"
    return [str(gain), radius, support]


def verify(browser, base):
    page = base/"demo.html"
    source = (ROOT/"cascade_interaction_demo.html").read_text()
    tests = CHECKS.replace("EXAMPLES", json.dumps([expected(k) for k in range(129)]))
    page.write_text(source.replace("</html>", tests+"</html>"))
    for width in (320, 390, 1190):
        raw = subprocess.check_output([
            browser, "--disable-background-networking", "--no-first-run", "--disable-default-apps",
            "--disable-gpu", "--hide-scrollbars", "--user-data-dir="+str(base/"profile"),
            f"--window-size={width},1500", "--dump-dom", page.as_uri()], text=True, timeout=30)
        if '<body data-checked="129-slider-4-buttons">' not in raw:
            raise RuntimeError(f"interactive check failed at {width} px")
        print(f"{width} px, 129 slider values, 4 preset buttons passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("browser", help="path to chrome-headless-shell")
    (ROOT.parents[1]/"build").mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=ROOT.parents[1]/"build", prefix="InteractionView.") as tmp:
        verify(parser.parse_args().browser, Path(tmp))
