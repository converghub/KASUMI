"""Optional functional browser tests. Use a dev Python with Playwright.

The parts are independent and may run at the same time:
    python tests/ui.py OUTPUT --part start
"""

import argparse
import json
import os
import subprocess
from fractions import Fraction
from math import inf, nextafter
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]


def test_decimal_bounds(page):
    # Compare exact decimal output to binary endpoints. Include a decimal
    # carry and both signs of the least subnormal.
    rng = Random(17)
    positive = [
        0.0,
        1.0,
        2.843967004471525e-20,
        1.2391992246006368e-16,
        nextafter(10.0, 0.0),
        nextafter(0.0, 1.0),
        nextafter(inf, 0.0),
    ]
    positive.extend(
        2.0 ** rng.randint(-1074, 1023) * (1 + rng.random()) for _ in range(512)
    )
    values = positive + [-x for x in positive]
    rows = page.evaluate(
        """async xs => {
       const {boundText} = await import('./studio/util.js');
       return xs.map(x => [6,8,10].map(p => [
         boundText(x,false,p),boundText(x,true,p)]));
    }""",
        values,
    )
    for x, records in zip(values, rows, strict=True):
        for p, (lo, hi) in zip((6, 8, 10), records, strict=True):
            a, b, exact = Fraction(lo), Fraction(hi), Fraction(x)
            assert a <= exact <= b, (x, lo, hi)
            assert (b - a) * 10 ** (p - 1) <= abs(exact), (x, p, lo, hi)


def test_plane_colours(page):
    # The plane shader must agree with the interpolation rule stated in
    # shaders.js. Blending once changed its sums on one GPU compiler, so
    # draw with and without it and compare every pixel to a CPU reference.
    worst = page.evaluate("""async () => {
      const g = await import('./studio/gl.js'), glsl = await import('./studio/shaders.js');
      const n = 9, W = 176; // no pixel centre lies on a sample line
      const at = (i, j) => 4e5 + 3e4 * Math.sin(1.7 * i + 0.9 * j) + 2e4 * Math.cos(2.3 * j - i);
      const hold = (v) => Math.min(n - 1, Math.max(0, v));
      const weights = (t) => {
        const s = t * t, c = s * t;
        return [-c + 2 * s - t, 3 * c - 5 * s + 2, -3 * c + 4 * s + t, c - s].map((v) => v / 2);
      };
      const exact = (x, y) => {
        const i = Math.floor(x), j = Math.floor(y), wx = weights(x - i), wy = weights(y - j);
        let sum = 0, lo = Infinity, hi = -Infinity;
        for (let q = 0; q < 4; q++) for (let p = 0; p < 4; p++) {
          const v = at(hold(i + p - 1), hold(j + q - 1));
          sum += wx[p] * wy[q] * v;
          if (p % 3 && q % 3) { lo = Math.min(lo, v); hi = Math.max(hi, v); }
        }
        return Math.min(hi, Math.max(lo, sum));
      };
      const pack = new Float32Array(2 * n * n).fill(1);
      for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) pack[2 * (j * n + i)] = at(i, j);
      const ramp = new Uint8Array(1024).map((_, i) => (i % 4 === 3 ? 255 : i >> 2));
      return [false, true].map((blend) => {
        const canvas = document.createElement('canvas');
        canvas.width = canvas.height = W;
        const gl = canvas.getContext('webgl2', { antialias: true });
        const lo = 3.4e5, hi = 4.6e5, m = n - 1;
        const field = g.texture(gl, { size: [n, n], format: 'rg32f', data: pack });
        const table = g.texture(gl, { size: [256, 1], data: ramp, linear: true });
        gl.viewport(0, 0, W, W);
        if (blend) { gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); }
        g.program(gl, ...glsl.flat).use({
          field, lut: table, frame: [0, 0, 1, 1], cells: [n, n], range: [lo, hi], bands: 0,
          disc: [0, 0, 0, 0], box: [0, 0, m, m], dim: 1,
          view: new Float32Array([2 / m, 0, 0, 0, 0, 2 / m, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1]),
        });
        gl.bindVertexArray(gl.createVertexArray());
        gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
        const px = new Uint8Array(4 * W * W);
        gl.readPixels(0, 0, W, W, gl.RGBA, gl.UNSIGNED_BYTE, px);
        let worst = 0;
        for (let b = 0; b < W; b++) for (let a = 0; a < W; a++) {
          const t = (exact(((a + 0.5) / W) * m, ((b + 0.5) / W) * m) - lo) / (hi - lo);
          worst = Math.max(worst, Math.abs(255 * Math.min(1, Math.max(0, t)) - px[4 * (b * W + a)]));
        }
        return worst;
      });
    }""")
    assert max(worst) < 1.2, worst


class Walk:
    """Drive the page as a person would. Every part has its own results."""

    def __init__(self, page, out):
        self.page, self.out, self.failures = page, out, []
        self.one = page.locator
        page.on("pageerror", lambda exc: self.failures.append(str(exc)))
        page.on(
            "console",
            lambda m: self.failures.append(m.text[:200]) if m.type == "error" else None,
        )
        page.set_default_timeout(60000)

    def enable(self, where):
        self.one(where).first.wait_for(state="visible")

    def eddies(self):
        """Rounds of circling air that the page draws behind the body."""
        self.page.wait_for_function("() => kasumi.viewer.stage.space?.eddies")
        return self.page.evaluate("kasumi.viewer.stage.space.eddies.upright.length")

    def snap(self, name):
        self.page.wait_for_timeout(500)  # the frame height is animated
        self.page.screenshot(path=self.out / (name + ".png"))

    def text(self, where):
        return self.one(where).inner_text()

    def until(self, where, start):
        """Wait until the text of an element starts with the given words."""
        self.page.wait_for_function(
            "([q, s]) => document.querySelector(q).innerText.startsWith(s)",
            arg=[where, start],
        )

    def ready(self):
        self.enable("#summary strong")
        # A picture of smoke alone has no colour scale to wait for.
        self.page.wait_for_function(
            "() => kasumi.viewer.row?.id === history.state?.run && kasumi.viewer.stage.mode !== 'none'"
        )
        self.one("#notice").wait_for(state="hidden")
        assert self.text("#headline") and self.text("#detail")
        if self.one("#tour").is_visible():
            # Every sentence of the guided look must have its numbers.
            words = self.page.evaluate("""async () => {
                const {shots} = await import('./studio/director.js');
                return shots(kasumi.viewer).map((s) => s.words);
            }""")
            assert len(words) > 1, words
            for q in words:
                assert q and not any(k in q for k in ("NaN", "undefined", "null", "—")), q
        if self.failures:
            raise RuntimeError(self.failures)
        print(
            self.text("#title"),
            self.text("#headline"),
            self.text("#summary").replace("\n", " "),
            self.text("#badge"),
            sep=" | ",
            flush=True,
        )

    def card(self, name):
        self.pick(name)
        self.one("#begin").click()
        # The click is answered at once, without a detour over the examples.
        assert not self.one("#blank").is_visible()
        self.finish()

    def pick(self, name):
        """Choose a topic on the first screen, and one of its examples."""
        if not self.one("#home").is_visible():
            self.one("#goHome").click()
        self.one(f"#models [data-type={name.split('-')[0]}]").click()
        card = self.one(f"#cards [data-card={name}]")
        if "on" not in card.get_attribute("class").split():
            card.click()

    def kind(self, name, preset=0):
        """Open an example with all of its inputs, without computing it."""
        self.pick(f"{name}-{preset}")
        # An example that needs a file has only one way on.
        plan = self.one("#plan")
        (plan if plan.is_visible() else self.one("#begin")).click()
        self.enable("#setupPane")
        self.one("#depth [data-key=full]").click()

    def setup(self):
        if not self.one("#setupPane").is_visible():
            self.one("#toggleSetup").click()
            self.enable("#setupPane")

    def preset(self, i):
        self.one("#preset").select_option(str(i))

    def submit(self):
        before = self.page.evaluate("history.state?.run ?? null")
        self.one("#solve").click()
        self.page.wait_for_function(
            "id => !document.getElementById('error').hidden || (history.state?.run ?? null) !== id",
            arg=before,
        )
        if self.one("#error").is_visible():
            raise RuntimeError(self.text("#error"))
        self.finish()

    def finish(self):
        self.page.wait_for_function(
            "() => !document.getElementById('readings').hidden || (!document.getElementById('progressArea').hidden && document.getElementById('progress').hidden)"
        )
        if self.one("#progressArea").is_visible():
            raise RuntimeError(self.text("#stage"))
        self.ready()

    def tab(self, name):
        self.one(f"[data-tab={name}]").click()
        return self.text("#panel")

    def layer(self, name):
        self.one(f"[data-layer={name}]").click()

    def saved(self, menu, item):
        # A menu fades out after use; wait until the last one is gone.
        self.page.wait_for_function("() => !document.querySelector('.options')")
        self.one(menu).click()
        with self.page.expect_download() as event:
            self.one(item).click()
        return Path(event.value.path()), event.value.suggested_filename


def guided(w):
    """The guided look moves the camera, and gives everything back."""
    page, one = w.page, w.one
    view = "JSON.stringify(kasumi.viewer.stage.goal)"
    before = page.evaluate(view)
    one("#tour").click()
    page.wait_for_function("() => kasumi.viewer.stage.guide?.k === 1")
    assert one("#endTour").is_visible() and not one("#camera").is_visible()
    assert page.evaluate(view) != before
    w.snap("guided")
    page.keyboard.press("Escape")
    one("#camera").wait_for()
    assert page.evaluate(view) == before
    # A film of it, ended early by hand.
    one("#camera").click()
    with page.expect_download() as event:
        one("button:has-text('見どころを動画で保存')").click()
        page.wait_for_function("() => kasumi.viewer.stage.guide?.t > 2")
        one("#endTour").click()
    assert Path(event.value.path()).stat().st_size > 100000


def start(w):
    """First screen, a plane result, exports, history and search."""
    page, one = w.page, w.one
    count = 0
    for name in page.evaluate("[...document.querySelectorAll('#models [data-type]')].map((b) => b.dataset.type)"):
        one(f"#models [data-type={name}]").click()
        page.wait_for_function(
            """(name) => {
                const cards = [...document.querySelectorAll('#cards [data-card]')];
                const all = [...document.querySelectorAll('#cards img, #poster img')];
                return cards.length && cards.every((c) => c.dataset.card.startsWith(name))
                    && all.length > cards.length && all.every((i) => i.naturalWidth > 0);
            }""",
            arg=name,
        )
        count += one("#cards [data-card]").count()
    assert count == 37, count
    one("#models [data-type=aero]").click()
    w.snap("home")
    w.card("aero-0")
    test_decimal_bounds(page)
    test_plane_colours(page)
    assert page.evaluate("kasumi.viewer.stage.mode") == "space"
    w.snap("cylinder")
    w.layer("lines")
    w.layer("tracers")
    guided(w)
    one("[data-mode=flat]").click()
    one("#notice").wait_for(state="hidden")
    one("#overlay").hover(position={"x": 230, "y": 245})
    w.enable("#probe")
    w.layer("mesh")
    w.layer("contour")
    w.layer("silk")
    # The arrow of the force has a place in the plane, too.
    chips = page.evaluate("""() => {
        const stage = kasumi.viewer.stage, chip = stage.chip.bind(stage), seen = [];
        stage.chip = (text, x, y, ...rest) => { seen.push([text, x, y]); return chip(text, x, y, ...rest); };
        stage.touch();
        return new Promise((done) => setTimeout(() => { delete stage.chip; done(seen); }, 400));
    }""")
    assert any(t.startswith("力 ") and x > 0 and y > 0 for t, x, y in chips), chips
    w.snap("plane")
    one("[data-mode=relief]").click()
    one("#notice").wait_for(state="hidden")
    page.wait_for_timeout(600)
    w.snap("relief")
    one("[data-mode=flat]").click()
    assert "中点での丸め方に対する感度" in w.tab("bound")
    one("#panel").scroll_into_view_if_needed()
    w.snap("bounds")
    one("#verify").click()
    page.wait_for_function("() => !document.getElementById('verify').disabled")
    assert "2種類" in w.text("#verified"), w.text("#verified")
    w.tab("graphs")
    w.enable("#curve")
    path, _ = w.saved("#share", "#save")
    with ZipFile(path) as z:
        names = z.namelist()
        assert "flow.vtu" in names and "receipt.json" in names and not z.testzip()
    path, name = w.saved("#share", "button:has-text('数値の表')")
    rows = path.read_text(encoding="utf-8-sig").splitlines()
    assert name.endswith(".csv") and rows[0] == "項目,値,単位" and len(rows) > 6
    path, name = w.saved("#camera", "button:has-text('画像で保存')")
    assert name.endswith(".png") and path.read_bytes()[:4] == b"\x89PNG"
    path, name = w.saved("#camera", "button:has-text('動画で保存')")
    assert name.endswith((".mp4", ".webm")) and path.stat().st_size > 100000, name
    # The list picture is written shortly after the first look at a result.
    page.wait_for_function("() => document.querySelector('#recent img')?.naturalWidth === 960")
    # Easy inputs: a knob changes the case, and the result is marked stale.
    w.setup()
    one("#depth [data-key=easy]").click()
    knob = one("#easy .knobs input[type=range]").first
    before = page.evaluate("JSON.stringify(kasumi.inspector.p)")
    knob.focus()
    knob.press("ArrowRight")
    assert page.evaluate("JSON.stringify(kasumi.inspector.p)") != before
    w.enable("#edited")
    w.submit()
    # Two results side by side.
    one("#compare").click()
    one(".option, .menu button, [role=menuitem]").first.click()
    w.enable("#second canvas")
    page.wait_for_timeout(700)
    # Both figures fit in the window, at one scale, and the second says so.
    page.wait_for_function(
        "() => { const [a, b] = ['viewport', 'second'].map((i) => document.getElementById(i).getBoundingClientRect());"
        " return a.top >= 0 && b.bottom <= innerHeight + 1; }"
    )
    page.wait_for_function("() => document.querySelector('#second small').textContent === '上と同じ縮尺'")
    w.snap("compare")
    one("#compare").click()
    one("#second").wait_for(state="hidden")
    # History: remove and bring back.
    one("#openHistory").click()
    w.enable("#past .entry")
    assert one("#past .entry").count() == 2
    one("#past [data-tip=履歴から消す]").first.click()
    page.wait_for_function("() => document.getElementById('total').innerText === '1'")
    one("#closeHistory").click()
    one("#toast button").click()
    page.wait_for_function("() => document.getElementById('total').innerText === '2'")
    # Search from the keyboard, then go back with the browser.
    page.keyboard.press("ControlOrMeta+k")
    one("#query").fill("球")
    w.enable("#hits button, #hits [role=option]")
    assert w.text("#hits [role=option]:first-of-type").startswith("球のまわりの流れ")
    w.snap("search")
    page.keyboard.press("Escape")
    one("#theme").click()
    page.wait_for_timeout(400)
    w.snap("light")


def flow(w):
    """Ducts and solids in space, and the three-grid comparison."""
    page, one = w.page, w.one
    w.kind("pipe")
    one("[name=shape]").select_option("duct")
    one("[name=resolution]").fill("3")
    w.submit()
    w.layer("slice")
    one("#axis").select_option("y")
    one("#slice").press("ArrowRight")
    w.until("#at", "y ")
    w.layer("haze")
    w.layer("iso")
    page.wait_for_timeout(500)
    w.snap("pipe")
    one("[data-mode=slice]").click()
    one("#notice").wait_for(state="hidden")
    w.snap("section")
    page.set_viewport_size({"width": 1110, "height": 740})
    w.kind("aero", 2)
    w.submit()
    assert "表面" in w.text("#legend")
    yaw = page.evaluate("kasumi.viewer.stage.goal.yaw")
    one("#overlay").hover()
    page.mouse.down()
    page.mouse.move(590, 400, steps=5)
    page.mouse.up()
    assert page.evaluate("kasumi.viewer.stage.goal.yaw") != yaw
    assert w.eddies() > 0
    w.snap("sphere")
    # Nothing in the computed flow runs back behind this plate.
    w.card("aero-1")
    assert w.eddies() == 0
    w.kind("pipe", 1)
    one("#study").check()
    one("#solve").click()
    w.enable("#series")
    page.wait_for_function(
        "() => document.querySelectorAll('#series button').length===3 && document.querySelector('#series p')"
    )
    one("#series button").last.click()
    w.ready()
    w.snap("series")


def files(w):
    """Reading one's own outline and solid, then a narrow window."""
    page, one = w.page, w.one
    for i, asset in [(4, "lens.csv"), (5, "bevel.obj")]:
        w.kind("aero", i)
        one("input[type=file]").set_input_files(ROOT / "examples" / asset)
        w.submit()
        w.snap("import" + str(i))
    page.set_viewport_size({"width": 412, "height": 860})
    page.wait_for_timeout(500)
    wide = page.evaluate("document.documentElement.scrollWidth")
    assert wide <= 412, wide
    w.snap("compact")
    one("#goHome").click()
    w.enable("#cards [data-card]")
    w.snap("compact-home")
    for width, height in [(320, 568), (900, 490)]:
        page.set_viewport_size({"width": width, "height": height})
        clipped = page.evaluate("""() => [...document.querySelectorAll('#side, #side .nav')]
          .filter(n => n.scrollWidth > n.clientWidth || n.scrollHeight > n.clientHeight)
          .map(n => n.id)""")
        assert not clipped, (width, clipped)
    one("#find").click()
    one("#query").fill("三相連成")
    one("#hits [role=option]").filter(has_text="三相連成を精密解析で開く").first.click()
    page.wait_for_url("**/analysis.html#coupled")
    w.until("#title", "三相連成の条件")
    assert one("#inputUnits").inner_text() == "無次元"


def heat(w):
    """Heat, liquid and gas examples."""
    page, one = w.page, w.one
    w.kind("thermal", 3)
    w.submit()
    w.snap("thermal")
    conditions = w.tab("config")
    assert (
        "両壁温度" in conditions
        and "入口温度" not in conditions
        and "設定温度" not in conditions
    )
    w.kind("water", 1)
    one("[name=mesh]").select_option("1")
    one("[name=duration]").fill("0.04")
    one("[name=frames]").fill("3")
    w.submit()
    # The film starts by itself; pause it, then drag to the end.
    assert page.evaluate("kasumi.viewer.stage.mode") == "tank"
    one("#play").click()
    now = w.text("#time")
    page.wait_for_timeout(300)
    assert w.text("#time") == now
    one("#last").click()
    w.until("#time", "0.040")
    w.snap("water")
    w.kind("shock")
    w.submit()
    w.snap("shock")
    # A dormant out-of-range wedge angle must not break the tube.
    one("[name=angle]").fill("50")
    one("[name=case]").select_option("tube")
    w.submit()
    assert float(one("[name=angle]").input_value()) == 15
    w.snap("tube")
    w.preset(2)
    one("[name=nx]").fill("64")
    w.submit()
    w.snap("vortex")


def impact(w):
    """The nondimensional gas-liquid-solid studies."""
    page, one = w.page, w.one
    w.kind("impact", 1)
    assert w.text("#inputUnits") == "無次元"
    assert not one("[name=density]").is_visible()
    w.submit()
    w.enable(".impactDiagram svg")
    page.wait_for_function("""() => {
        const mark = document.getElementById('impactTrace');
        return mark && Math.abs(mark.getAttribute('y1') - 22) + Math.abs(mark.getAttribute('y2') - 22) < 0.01;
    }""")
    page.set_viewport_size({"width": 1400, "height": 1016})
    one("#panel").scroll_into_view_if_needed()
    w.snap("impact")
    steps = one(".impactSteps button")
    steps.nth(1).click()
    w.until("#time", "t = 0.000")
    w.snap("impact-hit")
    # Sections of the saved states.
    one("[data-mode=custom]").click()
    one("#notice").wait_for(state="hidden")
    one("#field").select_option("vorticity")
    page.wait_for_function(
        "() => document.getElementById('unit').innerText.includes('渦の強さ')"
    )
    steps.last.click()
    page.wait_for_function(
        "() => document.querySelector('.impactSteps button:last-child').getAttribute('aria-pressed') === 'true'"
    )
    one("#followLiquid").click()
    w.until("#at", "x ")
    assert one("#followLiquid").get_attribute("aria-pressed") == "true"
    steps.nth(1).click()
    page.wait_for_function(
        "() => document.getElementById('time').innerText === 't = 0'"
    )
    assert one("#followLiquid").get_attribute("aria-pressed") == "true"
    one("#axis").select_option("z")
    w.until("#at", "z ")
    assert one("#followLiquid").get_attribute("aria-pressed") == "false"
    sensors = w.tab("sensors")
    assert "正値を確認" in sensors and "粘性と滑りの和" in sensors
    one("#panel").scroll_into_view_if_needed()
    w.snap("impact-flux")
    w.tab("inference")
    w.enable(".impactPair")
    assert "0.236404" in w.text(".impactPair")
    assert one(".impactDetails").first.locator("span").count() == 2
    assert one(".impactDetails").last.locator("span").count() == 1
    one("#panel").scroll_into_view_if_needed()
    w.snap("impact-inverse")
    bound = w.tab("bound")
    assert "反復" in bound and "保存時の丸め誤差上限" in bound
    one("#panel").scroll_into_view_if_needed()
    w.snap("impact-bounds")
    one("#verify").click()
    page.wait_for_function("() => !document.getElementById('verify').disabled")
    assert "全時刻" in w.text("#verified"), w.text("#verified")
    w.preset(2)
    one("[name=observation]").select_option("manual")
    one("[name=gauge1]").fill("0")
    one("[name=noise]").fill("0")
    w.submit()
    w.enable(".impactEmpty")
    page.set_viewport_size({"width": 412, "height": 860})
    w.snap("impact-empty")


def arc(w):
    """Curved interface: whole volume, sections, and the open amount of heat."""
    page, one = w.page, w.one
    page.set_viewport_size({"width": 1400, "height": 1016})
    w.card("arc-0")
    assert "0.8879 〜 0.8988" in w.text("#headline")
    w.snap("arc")
    w.setup()
    assert w.text("#easy .knobs").count("音速の 2 倍") == 1
    one("#closeSetup").click()
    # The layers with the wave between them, moved in time.
    assert page.evaluate("kasumi.viewer.stage.mode") == "stack"
    one("#play").click()
    one("#frame").fill("0")
    w.until("#time", "t = 0.000")
    w.layer("ties")
    w.layer("lid")
    w.snap("arc-lid")
    one("#last").click()
    page.wait_for_function(
        "() => document.getElementById('frame').value === document.getElementById('frame').max"
    )

    table = w.tab("arc")
    # Five digits here; the tab with the bounds has all of them.
    assert "0.89065" in table and "0.89334" in table and "1.551" in table
    selector, saved = one("#arcFraction"), w.text("#summary")
    selector.fill("750000")
    table = w.text(".arcGrid")
    assert "0.89604" in table and "1.551" in table
    assert w.text("#summary") == saved
    one(".arcTrial button").click()
    assert selector.input_value() == "250000"
    cut = one(".arcCuts button")
    cut.nth(0).click()
    page.wait_for_function("""() => document.getElementById("at").innerText.includes("上流")
        && document.getElementById("unit").innerText.includes("気体")""")
    w.snap("arc-cross")
    cut.nth(1).click()
    page.wait_for_function("""() => document.getElementById("at").innerText.includes("下流")
        && document.getElementById("unit").innerText.includes("圧力")""")
    one("#frame").fill("0")
    page.wait_for_function("() => document.getElementById('time').innerText === 't = 0'")
    cut.nth(2).click()
    w.until("#unit", "渦の強さ")
    one("#last").click()
    page.wait_for_function(
        "() => document.getElementById('time').dataset.full === 'true'"
    )
    w.snap("arc-curl")
    bound = w.tab("bound")
    assert one(".arcBounds > div").count() == 3 and "0.8933419770075197" in bound
    one("#verify").click()
    page.wait_for_function("() => !document.getElementById('verify').disabled")
    assert "全時刻" in w.text("#verified"), w.text("#verified")
    w.snap("arc-bounds")
    # Every example can be computed and opened as a volume.
    for i in range(1, 5):
        w.card(f"arc-{i}")
        assert page.evaluate("kasumi.viewer.stage.mode") == "stack"
    page.set_viewport_size({"width": 390, "height": 844})
    w.tab("arc")
    selector.scroll_into_view_if_needed()
    assert page.evaluate("() => document.documentElement.scrollWidth <= innerWidth")
    w.snap("arc-phone")


def thermo(w):
    """Bounds on the heat from a table of measurements."""
    page, one = w.page, w.one
    w.pick("thermo-sensor")
    one("#begin").click()
    save = one("#ctSave")
    save.wait_for()

    def exact():
        # The examples start with four digits.
        one("#ctDigits").fill("12")
        assert save.is_hidden()
        one("#ctRun").click()
        save.wait_for()

    answer = w.text("#ctAnswer")
    assert "36.257" in answer and "44.742" in answer
    w.snap("thermo-short")
    exact()
    answer = w.text("#ctAnswer")
    assert "36.25735931288" in answer and "44.74264068712" in answer
    w.snap("thermo")
    for key, expected in [
        ("lens", "31.5 ± 0.5"),
        ("known", "32 ± 0"),
        ("planes", "13.4 ± 0.4"),
        ("conflict", None),
        ("double", "39.353863470032 ± 3.096504157152"),
    ]:
        one("#ctPreset").select_option(key)
        save.wait_for()
        exact()
        if expected is None:
            assert "両立しません" in w.text("#ctAnswer")
            assert one("#ctRounding").is_hidden() and one("#ctBand").is_hidden()
            w.snap("thermo-conflict")
        else:
            one("#ctRounding").evaluate("e => e.open = true")
            assert expected in w.text("#ctOptimal"), w.text("#ctOptimal")
            assert one("#ctChart svg").is_visible()
    assert "24.099221227184" in w.text("#ctOptimal")
    with page.expect_download() as d:
        save.click()
    with ZipFile(d.value.path()) as z:
        assert not z.testzip()
        assert set(z.namelist()) == {
            "input.csv",
            "certificate.json",
            "result.json",
            "options.json",
            "bounds.csv",
            "Proof.lean",
        }
        r = json.loads(z.read("result.json"))
        assert r["options"]["temperature"] == "3" and r["rows"] == 3
        assert "√185" in r["heat"]["high"]["exact"]
        assert r["rate"]["quantized"]["radius"] == "1.896213792858"
        assert b"import ImpactReceiptQuantize" in z.read("Proof.lean")
    # An edited input must not keep an old answer or its download.
    one("#ctT").fill("1")
    assert save.is_hidden() and save.get_attribute("href") is None
    assert one("#ctResults").is_hidden()
    one("#ctT").fill("0")
    with page.expect_file_chooser() as chooser:
        one("#ctFile").click()
    chooser.value.set_files(ROOT / "examples/thermo-lens.csv")
    page.wait_for_function(
        "() => document.getElementById('ctCSV').value.includes('549.72')"
    )
    assert save.is_hidden()
    one("#ctCSV").press("Meta+Enter")
    save.wait_for()
    assert "8点" in w.text("#ctStatus")
    assert "31" in w.text("#ctAnswer") and "32" in w.text("#ctAnswer")
    page.set_viewport_size({"width": 390, "height": 830})
    one("#ctRun").click()
    save.wait_for()
    assert one("#thermo").evaluate("e => e.scrollWidth <= e.clientWidth")
    w.snap("thermo-phone")
    one("#ctClose").click()
    one("#thermo").wait_for(state="hidden")


def papers(w):
    """The guide to the papers, from the menu to the last long note."""
    with w.page.expect_popup() as event:
        w.one("#papers").click()
    g = Walk(event.value, w.out)
    page, one = g.page, g.one
    page.set_viewport_size({"width": 1440, "height": 900})
    page.wait_for_load_state()
    assert "tone" not in page.url and page.evaluate("document.documentElement.dataset.theme") == "dark"
    level = "() => document.documentElement.scrollWidth <= innerWidth"
    # All titles are on the first screen, next to the newest paper.
    assert one("#rows a:visible").count() == 24 and one(".paper:visible").count() == 1
    assert page.evaluate("() => { const n = document.querySelector('#list'); return n.scrollHeight <= n.clientHeight }")
    g.snap("papers")
    names = page.evaluate("() => [...document.querySelectorAll('#rows a')].map((a) => a.dataset.id)")
    page.keyboard.press("/")
    page.keyboard.type("逆流")
    assert one("#rows a:visible").count() == 1
    page.keyboard.press("Enter")
    one("#simplex").wait_for()
    page.keyboard.press("Escape")
    assert one("#rows a:visible").count() == 24
    one("#find").fill("ない言葉")
    one("#none").wait_for()
    one("#find").fill("")
    # Every word in a drawing is large enough, inside the page and clear of the others.
    check = """(n) => {
      const frame = document.querySelector('main').getBoundingClientRect();
      const svg = [...document.querySelectorAll(`#${n} figure svg`)].find((s) => s.getBoundingClientRect().width);
      const zoom = svg.getScreenCTM().a;
      const words = [...svg.querySelectorAll('text')].map((t) => [t, t.getBoundingClientRect()]);
      const bad = [];
      words.forEach(([t, a], i) => {
        if (a.left < frame.left || a.right > frame.right) bad.push('outside: ' + t.textContent);
        if (parseFloat(getComputedStyle(t).fontSize) * zoom < 12) bad.push('small: ' + t.textContent);
        for (const [u, b] of words.slice(i + 1))
          if (Math.min(a.right, b.right) - Math.max(a.left, b.left) > 2 && Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top) > 4)
            bad.push('overlap: ' + t.textContent + ' / ' + u.textContent);
      });
      return bad;
    }"""
    for name in names:
        page.evaluate("(n) => { location.hash = n }", name)
        one(f"#{name}").wait_for()
        assert one(".paper:visible").count() == 1
        assert one("#rows a[aria-current]").get_attribute("data-id") == name
        out = page.evaluate(check, name)
        assert not out, (name, out)
        assert page.evaluate(level), name
    g.snap("paper")
    page.locator("body").click(position={"x": 1400, "y": 880})
    page.keyboard.press("ArrowRight")
    one(f"#{names[0]}").wait_for()
    one(".paper:visible .onward .primary").click()
    page.wait_for_url("**/thermal.html")
    assert one("math").count() > 20 and one("#contents a").count() > 3
    one("#tone").click()
    g.snap("paper-note")
    base = page.url.rsplit("/", 1)[0]
    # A phone shows the list first, then one paper.
    page.set_viewport_size({"width": 390, "height": 844})
    page.goto(base + "/index.html")
    assert page.evaluate("document.documentElement.dataset.theme") == "light"
    assert page.evaluate(level) and not one(".paper:visible").count()
    g.snap("papers-phone")
    one("#rows a").nth(1).click()
    one(f"#{names[1]}").wait_for()
    assert not one("#rows a:visible").count()
    for name in names:
        page.evaluate("(n) => { location.hash = n }", name)
        one(f"#{name}").wait_for()
        out = page.evaluate(check, name)
        assert not out, (name, out)
        assert page.evaluate(level), name
    g.snap("paper-phone")
    one(".paper:visible .back").click()
    one("#rows a").first.wait_for()
    notes = sorted(f.name for f in (ROOT.parent / "research/output/guide").glob("*.html"))
    assert len(notes) >= 25
    for note in notes:
        page.goto(f"{base}/{note}")
        assert page.evaluate(level), note
        broken = page.evaluate("() => document.querySelectorAll('merror').length")
        assert not broken, note
    if g.failures:
        raise RuntimeError(g.failures)


PARTS = {f.__name__: f for f in (start, flow, files, heat, impact, arc, thermo, papers)}


def run(out, part):
    out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as temp, sync_playwright() as api:
        app = subprocess.Popen(
            [ROOT / "build/runtime/bin/python", "cae.py", "serve", "--root", temp],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            text=True,
        )
        try:
            url = app.stdout.readline().strip()
            browser = api.chromium.launch(
                executable_path=os.getenv("CAE_CHROME"),
                args=["--use-angle=metal", "--enable-gpu", "--ignore-gpu-blocklist"],
            )
            page = browser.new_page(
                viewport={"width": 1370, "height": 912}, color_scheme="dark"
            )
            w = Walk(page, out)
            page.goto(url)
            page.wait_for_selector("body.ready")
            try:
                PARTS[part](w)
                if w.failures:
                    raise RuntimeError(w.failures)
            except Exception:
                page.screenshot(path=out / (part + "-error.png"))
                raise
            finally:
                browser.close()
        finally:
            app.terminate()
            app.wait(timeout=10)
            app.stdout.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--short", action="store_true", help="only the first part")
    parser.add_argument("--part", choices=PARTS, help="one part; default is all")
    args = parser.parse_args()
    for name in [args.part or "start"] if args.part or args.short else PARTS:
        print("--", name, flush=True)
        run(args.output, name)
