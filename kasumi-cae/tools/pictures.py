"""Redraw the pictures of the first screen from computed results.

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
SIZE = (900, 600)
# What each picture shows: view, field, layers on and off, camera, and the
# moment as a share of the run.
SCENES = {
    "aero-0": dict(zoom=1.5, px=0.02),
    "aero-1": dict(zoom=1.5, px=0.02),
    "aero-2": dict(zoom=1.55, px=0.03),
    "aero-3": dict(zoom=1.5, px=0.03),
    "aero-4": dict(zoom=1.5, px=0.02),
    "aero-5": dict(zoom=1.5, px=0.03),
    "pipe-0": dict(zoom=1.3),
    "pipe-1": dict(zoom=1.12),
    "pipe-2": dict(zoom=1.3),
    "pipe-3": dict(zoom=1.3),
    "thermal-0": dict(field="temperature", zoom=1.5, px=0.02),
    "thermal-1": dict(field="temperature", zoom=1.12),
    "thermal-2": dict(field="temperature", zoom=1.3),
    "thermal-3": dict(field="temperature", zoom=1.12),
    "water-0": dict(time=0.78, zoom=1.06, pitch=0.34),
    "water-1": dict(time=1.0, zoom=1.12, pitch=0.2),
    "water-2": dict(time=0.0, zoom=1.04, yaw=-0.12, pitch=0.12),
    "water-3": dict(time=0.27, zoom=1.1, pitch=0.3, py=0.02),
    "water-4": dict(time=0.55, zoom=1.12, py=0.02),
    "shock-0": dict(zoom=1.25),
    "shock-1": dict(time=0.8, zoom=1.12),
    "shock-2": dict(time=0.62, zoom=1.15),
    "impact-0": dict(time=0.62, zoom=1.12),
    "impact-1": dict(time=0.9, field="temperature", zoom=1.12),
    "impact-2": dict(time=0.8, zoom=1.12),
    "impact-3": dict(time=0.8, field="pressure", zoom=1.12),
    "arc-0": dict(time=0.8, field="temperature", zoom=1.28),
    "arc-1": dict(time=0.8, field="solid", zoom=1.28),
    "arc-2": dict(time=0.8, field="vorticity", zoom=1.28),
    "arc-3": dict(time=0.8, field="temperature", zoom=1.28),
    "arc-4": dict(time=0.9, field="strain", zoom=1.28),
}
BANDS = ["sensor", "double", "lens", "planes", "known", "conflict"]
FILES = {"aero-4": ("断面の読込み", "lens.csv"), "aero-5": ("立体の読込み", "bevel.obj")}

DRAW = """async ([s, w, h, fine]) => {
  const { viewer } = kasumi, { stage } = viewer;
  const wait = (ms) => new Promise((r) => setTimeout(r, ms));
  if (s.view && viewer.view !== s.view) await viewer.setView(s.view);
  const pick = document.getElementById('field');
  if (s.field && pick.value !== s.field) {
    if (![...pick.options].some((o) => o.value === s.field)) return 'fields: ' + [...pick.options].map((o) => o.value);
    pick.value = s.field;
    await viewer.fetch();
  }
  viewer.pause();
  for (const k of s.on || []) stage.layers[k] = true;
  for (const k of s.off || []) stage.layers[k] = false;
  stage.home();
  for (const k of ['yaw', 'pitch', 'px', 'py']) if (s[k] != null) stage.goal[k] = s[k];
  stage.cam = { ...stage.goal };
  stage.touch();
  await wait(300);
  const c = await viewer.thumbnail(w, h, { ...s, fine, samples: 72 });
  return c.toDataURL('image/webp', 0.84);
}"""

# The range of the heating as a bar on the same table, under the measured
# points. Widths and places are those of the certified report.
BAND = """([{ map, options, workBand, status }, w, h, fine]) => {
  const canvas = document.createElement('canvas');
  [canvas.width, canvas.height] = [w * fine, h * fine];
  const c = canvas.getContext('2d');
  c.scale(fine, fine);
  const room = (y, from, to) => {
    const g = c.createRadialGradient(w / 2, y, 0, w / 2, y, 0.75 * w);
    g.addColorStop(0, from);
    g.addColorStop(1, to);
    return g;
  };
  c.fillStyle = room(0.8 * h, '#34363b', '#131417');
  c.fillRect(0, 0, w, h);
  const [blue, warm] = ['#2f86ee', '#f0672a'],
    [x0, x1, y0, tall] = [0.13 * w, 0.87 * w, 0.62 * h, 0.115 * h];
  const bar = () => {
    const b = document.createElement('canvas');
    [b.width, b.height] = [canvas.width, canvas.height];
    const q = b.getContext('2d');
    q.scale(fine, fine);
    q.beginPath();
    q.roundRect(x0, y0, x1 - x0, tall, 14);
    q.clip();
    const at = (v) => x0 + ((x1 - x0) * v) / 1e6,
      [a, z] = workBand || [0, 0];
    q.fillStyle = blue;
    q.fillRect(x0, y0, at(a) - x0, tall);
    q.fillStyle = warm;
    q.fillRect(at(a), y0, x1 - at(a), tall);
    q.save();
    q.beginPath();
    q.rect(at(a), y0, at(z) - at(a), tall);
    q.clip();
    q.strokeStyle = blue;
    q.lineWidth = 13;
    for (let x = x0 - 2 * tall; x < x1 + tall; x += 32) {
      q.beginPath();
      q.moveTo(x, y0 + tall + 8);
      q.lineTo(x + tall + 16, y0 - 8);
      q.stroke();
    }
    q.restore();
    q.fillStyle = '#17181b';
    for (const v of new Set([a, z])) if (v > 0) q.fillRect(at(v) - 1.5, y0, 3, tall);
    const shine = q.createLinearGradient(0, y0, 0, y0 + tall);
    shine.addColorStop(0, 'rgba(255,255,255,.34)');
    shine.addColorStop(0.16, 'rgba(255,255,255,.10)');
    shine.addColorStop(0.55, 'rgba(0,0,0,0)');
    shine.addColorStop(1, 'rgba(0,0,0,.30)');
    q.fillStyle = shine;
    q.fillRect(x0, y0, x1 - x0, tall);
    return b;
  };
  if (workBand) {
    const b = bar();
    // Its image on the table, then its glow, then the bar.
    c.save();
    c.filter = 'blur(5px)';
    c.globalAlpha = 0.26;
    c.translate(0, 2 * (y0 + tall) + 12);
    c.scale(1, -1);
    c.drawImage(b, 0, 0, w, h);
    c.restore();
    c.save();
    c.filter = 'blur(26px)';
    c.globalAlpha = 0.5;
    c.drawImage(b, 0, 0, w, h);
    c.restore();
    c.drawImage(b, 0, 0, w, h);
  }
  const low = workBand ? 0.5 : 0.74,
    to = ([x, y]) => [x0 + ((x1 - x0) * x) / 1e6, h * (low - ((low - 0.16) * y) / 1e6)];
  c.strokeStyle = 'rgba(255,255,255,.075)';
  c.lineWidth = 1;
  for (let k = 0; k <= 4; k++) {
    const [x, y] = to([k * 2.5e5, k * 2.5e5]);
    c.beginPath();
    c.moveTo(x0, y);
    c.lineTo(x1, y);
    c.moveTo(x, to([0, 0])[1]);
    c.lineTo(x, to([0, 1e6])[1]);
    c.stroke();
  }
  const glow = (color, size, draw) => {
    c.save();
    c.shadowColor = color;
    c.shadowBlur = size * fine;
    draw();
    draw();
    c.restore();
  };
  const [p, q] = [options.left, options.right].map((k) => to(map.points[k - 1])),
    corner = [q[0], p[1]];
  c.lineCap = 'round';
  for (const [from, end, color] of workBand ? [[p, corner, blue], [corner, q, warm]] : [])
    glow(color, 18, () => {
      c.strokeStyle = color;
      c.lineWidth = 5;
      c.beginPath();
      c.moveTo(...from);
      c.lineTo(...end);
      c.stroke();
    });
  map.points.forEach((v, i) => {
    const [x, y] = to(v),
      color = i + 1 === options.left ? blue : i + 1 === options.right ? warm : '#d6d9e0';
    glow(color, 22, () => {
      const g = c.createRadialGradient(x - 4, y - 5, 1, x, y, 13);
      g.addColorStop(0, '#fff');
      g.addColorStop(0.35, color);
      g.addColorStop(1, color);
      c.fillStyle = g;
      c.beginPath();
      c.arc(x, y, i + 1 === options.left || i + 1 === options.right ? 13 : 9, 0, 7);
      c.fill();
    });
  });
  return canvas.toDataURL('image/webp', 0.84);
}"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("url")
    parser.add_argument("names", nargs="*")
    parser.add_argument("--output", type=Path, default=ROOT / "web")
    parser.add_argument("--fine", type=float, default=2, help="pixels per point")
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
        for name in args.names or [*SCENES, *("thermo-" + k for k in BANDS)]:
            kind, index = name.split("-")
            if kind == "thermo":
                data = page.evaluate(BAND, [band(page, index), *SIZE, args.fine])
            else:
                open_example(page, name)
                data = page.evaluate(DRAW, [SCENES[name], *SIZE, args.fine])
            if not data.startswith("data:"):
                raise SystemExit(name + ": " + data)
            image = base64.b64decode(data.split(",", 1)[1])
            (args.output / f"pic-{name}.webp").write_bytes(image)
            print(name, len(image), flush=True)
        browser.close()


def band(page, name):
    page.click("#goHome")
    page.click("#models [data-type=thermo]")
    card = page.locator(f"#cards [data-card=thermo-{name}]")
    if "on" not in card.get_attribute("class").split():
        card.click()
    with page.expect_response(lambda r: r.url.endswith("/thermo") and r.ok) as got:
        page.click("#begin")
    report = got.value.json()["result"]
    page.click("#ctClose")
    return report


def open_example(page, name):
    label, file = FILES.get(name, (None, None))
    if not (label and page.evaluate("label => kasumi.open(label)", label)):
        page.click("#goHome")
        page.click(f"#models [data-type={name.split('-')[0]}]")
        card = page.locator(f"#cards [data-card={name}]")
        if "on" not in card.get_attribute("class").split():
            card.click()
        page.click("#begin")
        if file:
            page.set_input_files("input[type=file]", ROOT / "examples" / file)
            page.click("#solve")
    page.wait_for_selector("#summary strong")
    page.wait_for_selector("#notice", state="hidden")
    page.wait_for_function(
        "() => { const { viewer } = kasumi, { stage } = viewer;"
        " return stage.mode !== 'none' && (viewer.view !== 'tank' || stage.tank)"
        " && (!stage.layers.smoke || stage.mode !== 'space' || stage.space.born != null); }"
    )


if __name__ == "__main__":
    main()
