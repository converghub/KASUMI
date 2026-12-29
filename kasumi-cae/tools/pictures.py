"""Redraw the pictures on the example cards from computed results.

Needs a development Python with Playwright and a running application:
    python tools/pictures.py http://127.0.0.1:PORT/KEY/ [aero-0 …]
Missing results are computed first. Every picture shows saved fields.
"""

import argparse
import base64
import os
from pathlib import Path

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]
# field, view, layers on, layers off, camera and slice for each card.
SCENES = {
    "aero-0": dict(field="speed"),
    "aero-1": dict(field="speed", on=["lines"], off=["tracers"]),
    "aero-2": dict(on=["lines"], zoom=2.3, yaw=-0.75, pitch=0.3, px=0.05),
    "aero-3": dict(on=["lines"], zoom=2.3, yaw=-0.85, pitch=0.42, px=0.05),
    "aero-4": dict(field="speed", on=["lines"], off=["tracers"]),
    "aero-5": dict(on=["lines"], zoom=2.3, yaw=-0.8, pitch=0.4, px=0.05),
    "pipe-0": dict(field="speed", axis="z", zoom=1.3),
    "pipe-1": dict(field="speed"),
    "pipe-2": dict(field="speed", on=["lines"], axis="x", at=0.55, zoom=1.5, yaw=-0.95, pitch=0.32),
    "pipe-3": dict(field="speed", axis="x", at=0.4, zoom=1.5, yaw=-0.8, pitch=0.3),
    "thermal-0": dict(field="temperature"),
    "thermal-1": dict(field="temperature", on=["lines"], off=["tracers"]),
    "thermal-2": dict(field="temperature", axis="z", zoom=1.3),
    "thermal-3": dict(field="temperature", on=["lines"], off=["tracers"]),
    "water-0": dict(time=0.3, zoom=1.3, py=0.03),
    "water-1": dict(time=1.0, zoom=1.15, yaw=-0.4, pitch=0.16),
    "water-2": dict(time=0.0, zoom=1.15, yaw=-0.2, pitch=0.2),
    "water-3": dict(time=0.62, zoom=1.45, yaw=-0.62, pitch=0.34),
    "water-4": dict(time=0.35, zoom=2.1, yaw=-2.32, pitch=0.42, py=0.09),
    "shock-0": dict(field="pressure", on=["lines"], zoom=1.0),
    "shock-1": dict(field="pressure"),
    "shock-2": dict(field="temperature", on=["lines"], zoom=1.3),
    "impact-0": dict(field="speed", frame=0.6, on=["lines"]),
    "impact-1": dict(field="temperature", frame=1.0),
    "impact-2": dict(field="speed", frame=0.7, on=["lines"]),
    "impact-3": dict(field="pressure", frame=0.8, on=["lines"]),
    "arc-0": dict(field="temperature", frame=1.0, zoom=1.12),
    "arc-1": dict(field="solid", frame=1.0, zoom=1.12),
    "arc-2": dict(field="vorticity", frame=1.0, on=["haze", "tracers"], off=["block"], zoom=1.12),
    "arc-3": dict(field="temperature", frame=0.6, zoom=1.12),
    "arc-4": dict(field="strain", frame=1.0, zoom=1.12),
}
FILES = {"aero-4": ("断面の読込み", "lens.csv"), "aero-5": ("立体の読込み", "bevel.obj")}

DRAW = """async ([s, w, h]) => {
  const { viewer } = kasumi, stage = () => viewer.stage;
  const wait = (ms) => new Promise((r) => setTimeout(r, ms));
  const pick = document.getElementById('field');
  if (s.field && pick.value !== s.field) {
    if (![...pick.options].some((o) => o.value === s.field)) return 'fields: ' + [...pick.options].map((o) => o.value);
    pick.value = s.field;
    pick.dispatchEvent(new Event('change', { bubbles: true }));
    await wait(700);
  }
  if (s.axis) {
    const axis = document.getElementById('axis');
    axis.value = s.axis;
    axis.dispatchEvent(new Event('change', { bubbles: true }));
    await wait(500);
  }
  if (s.at) stage().look.slice = { axis: s.axis, at: s.at };
  if (s.frame != null && viewer.data.frames?.length) {
    const f = document.getElementById('frame');
    f.value = Math.round(s.frame * f.max);
    f.dispatchEvent(new Event('input', { bubbles: true }));
    await wait(1200);
  }
  for (const k of s.on || []) stage().layers[k] = true;
  for (const k of s.off || []) stage().layers[k] = false;
  for (const k of ['yaw', 'pitch', 'px', 'py']) if (s[k] != null) stage().cam[k] = stage().goal[k] = s[k];
  stage().touch();
  await wait(1600);
  const c = viewer.thumbnail(w, h, s);
  return c.toDataURL('image/jpeg', 0.84);
}"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("url")
    parser.add_argument("names", nargs="*")
    parser.add_argument("--output", type=Path, default=ROOT / "web")
    args = parser.parse_args()
    with sync_playwright() as api:
        browser = api.chromium.launch(
            executable_path=os.getenv("CAE_CHROME"),
            args=["--use-angle=metal", "--enable-gpu", "--ignore-gpu-blocklist"],
        )
        page = browser.new_page(viewport={"width": 1370, "height": 912})
        page.set_default_timeout(600000)
        page.goto(args.url)
        page.wait_for_selector("body.ready")
        for name in args.names or SCENES:
            page.click("#goHome")
            opened = name in FILES and page.evaluate(
                "label => kasumi.open(label)", FILES[name][0]
            )
            if not opened:
                page.click(f"[data-card={name}]")
            if name in FILES and not opened:
                page.set_input_files("input[type=file]", ROOT / "examples" / FILES[name][1])
                page.click("#solve")
            page.wait_for_selector("#summary strong")
            page.wait_for_selector("#notice", state="hidden")
            page.wait_for_timeout(1200)
            data = page.evaluate(DRAW, [SCENES[name], 480, 270])
            if not data.startswith("data:"):
                raise SystemExit(name + ": " + data)
            image = base64.b64decode(data.split(",", 1)[1])
            (args.output / f"pic-{name}.jpg").write_bytes(image)
            print(name, len(image), flush=True)
        browser.close()


if __name__ == "__main__":
    main()
