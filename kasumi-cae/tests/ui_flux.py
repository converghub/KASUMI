"""Optional end-to-end checks of the shock-heating dialog using Playwright."""

import argparse
import json
import os
import subprocess
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import urljoin
from zipfile import ZipFile

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]


def calculate(page, action):
    with page.expect_response(urljoin(page.url, "flux")) as post:
        action()
    response = post.value
    assert response.ok, response.text()
    report = response.json()
    r = report["result"]
    page.locator("#fxSave").wait_for()
    assert page.get_attribute("#fxSave", "href") == report["download"]
    assert page.inner_text("#fxBaseline") == r["baseline"]
    assert page.is_visible("#fxVerdict") == (r["compatibility"] != "unchecked")
    if r["compatibility"] != "unchecked":
        assert page.get_attribute("#fxVerdict", "data-state") == r["compatibility"]
    for element, key in (("Range", "heat"), ("Correction", "correction")):
        assert page.locator(f"#fx{element} code").all_text_contents() == list(
            dict.fromkeys(r[key])
        )
    assert page.is_visible("#fxInversion") == bool(r["inverse_mach"])
    if r["inverse_mach"]:
        assert page.locator("#fxInverse code").all_text_contents() == [
            *dict.fromkeys(r["inverse_mach"]),
            *dict.fromkeys(r["inverse_w"]),
        ]
    return r


def edit(page, **fields):
    for name, value in fields.items():
        page.fill("#fx" + name, value)
    assert page.is_hidden("#fxResults")
    assert page.is_hidden("#fxSave") and page.get_attribute("#fxSave", "href") is None


def submit(page, **fields):
    edit(page, **fields)
    return calculate(page, lambda: page.click("#fxRun"))


def layout(page, out, tag):
    for width in (1370, 801, 768, 390, 320):
        page.set_viewport_size({"width": width, "height": 910})
        # The end circles are centred on the axis endpoints. Include their
        # radius in the chart check. Native selects in WebKit report an
        # extra scroll pixel even for a single short option: measure its text.
        overflow = page.evaluate(
            """() => {
              const rect = e => e.getBoundingClientRect();
              const root = rect(document.querySelector('#flux'));
              const chart = rect(document.querySelector('#fxChart'));
              const ctx = document.createElement('canvas').getContext('2d');
              return [...document.querySelectorAll('#flux,#flux *')].filter(e => {
                const box = rect(e);
                if (!box.width) return false;
                if (box.left < root.left || box.right > root.right) return true;
                if (e.matches('#fxBand,.fx-axis'))
                  return box.left - 6 < chart.left || box.right + 6 > chart.right;
                if (e.tagName === 'SELECT') {
                  ctx.font = getComputedStyle(e).font;
                  return [...e.options].some(o => ctx.measureText(o.label).width + 36 > e.clientWidth);
                }
                return e.clientWidth && e.scrollWidth > e.clientWidth;
              }).map(e => [e.id, e.tagName, e.scrollWidth, e.clientWidth]);
            }"""
        )
        assert not overflow, (width, overflow)
        if width in (1370, 390):
            if width == 390:
                page.locator("#fxBody").evaluate("e => e.scrollTop = 0")
                page.screenshot(path=out / f"{tag}-form.png")
                page.locator("#fxPane").evaluate("e => e.scrollIntoView()")
            page.screenshot(path=out / f"{tag}-{width}.png")
    page.set_viewport_size({"width": 1370, "height": 910})


def archive(page, expected):
    # Eight newer calculations in another tab displace the original bundle.
    # Save must resolve a fresh bundle describing this result.
    href = page.get_attribute("#fxSave", "href")
    api = page.context.request
    for n in range(8):
        result = api.post(
            urljoin(page.url, "flux"),
            headers={"X-Kasumi": "1"},
            data={**expected["input"], "terms": n},
        )
        assert result.ok, result.text()
    assert api.get(urljoin(page.url, href)).status == 404
    with page.expect_download() as event:
        page.click("#fxSave")
    assert event.value.suggested_filename == "KASUMI-flux.zip"
    with ZipFile(event.value.path()) as z:
        assert not z.testzip()
        assert set(z.namelist()) == {"input.json", "result.json", "Proof.lean"}
        assert json.loads(z.read("input.json")) == expected["input"]
        assert json.loads(z.read("result.json")) == expected
        assert b"import ImpactFluxExport" in z.read("Proof.lean")


def delay(page, button):
    # Delay consumption of one real HTTP response until a newer input is live.
    page.evaluate(
        """() => {
          const send = window.fetch;
          window.fetch = async (...args) => {
            if (args[0] !== 'flux') return send(...args);
            window.fetch = send;
            const response = await send(...args);
            const data = await response.json();
            response.json = () => new Promise(resolve => {
              window.releaseFlux = () => {
                delete window.releaseFlux;
                resolve(data);
              };
            });
            return response;
          };
        }"""
    )
    page.click(button)
    page.wait_for_function("() => !!window.releaseFlux")


def release(page):
    page.evaluate(
        """() => new Promise(resolve => {
            window.releaseFlux();
            requestAnimationFrame(() => requestAnimationFrame(() => resolve()));
        })"""
    )


def races(page):
    # Late failure and late success must not replace the new result.
    for gamma in ("1", "2"):
        edit(page, Gamma=gamma, Mach="2", Heat="", Terms="32")
        delay(page, "#fxRun")
        submit(page, Gamma="7/5")
        href = page.get_attribute("#fxSave", "href")
        release(page)
        assert page.is_hidden("#fxError")
        assert page.get_attribute("#fxSave", "href") == href

    requests = []

    def record(req):
        if req.url.endswith("/bundle"):
            requests.append(req.method)

    page.on("request", record)
    try:
        delay(page, "#fxSave")
        edit(page, Rho="2")
        release(page)
        assert page.is_hidden("#fxSave") and page.is_hidden("#fxResults")
        assert not requests

        # A response to the same input must match the displayed result.
        # Simulate an inconsistent replay and require the ZIP to stay closed.
        submit(page, Rho="2")

        def mismatch(route):
            response = route.fetch()
            body = response.json()
            body["result"]["baseline"] = "0"
            route.fulfill(response=response, json=body)

        page.route(urljoin(page.url, "flux"), mismatch, times=1)
        page.click("#fxSave")
        page.wait_for_function(
            "() => document.querySelector('#fxStatus').textContent.includes('一致しません')"
        )
        assert not requests
    finally:
        page.remove_listener("request", record)


def walk(page, out):
    # Let the CAE's automatic startup solve finish: Ctrl+Enter inside the
    # dialog must never enqueue another project run.
    page.locator("#summary strong").first.wait_for()
    page.locator("#unit:not(:empty)").first.wait_for()
    page.locator("#notice").wait_for(state="hidden")
    history = page.inner_text("#total")
    page.click("#openThermo")
    page.locator("#ctSave").wait_for()
    page.fill("#ctT", "13/7")
    original = page.input_value("#ctCSV")
    r = calculate(page, lambda: page.click("#openFlux"))
    assert r["input"] == {
        "gamma": "7/5",
        "rho": "1",
        "drop": "1",
        "mach": "2",
        "heat": None,
        "terms": 32,
    }
    assert r["baseline"] == "1/5" and r["state"]["compression"] == "8/3"
    assert page.locator("#fxState dd").all_text_contents() == [
        "8/3",
        "3/4",
        "8/5",
        "16/35",
    ]
    assert page.locator("#fxRange u").all_text_contents() == ["0", "1"]
    page.click("#fxScope summary")
    assert (
        "上流の有効圧力 p+p∞>0 を仮定します。実圧 p≥0 の制約は課しません。"
        in page.inner_text("#fxScope")
    )
    page.click("#fxScope summary")
    page.locator("#fxPane").evaluate("e => e.scrollTop = 0")
    layout(page, out, "known")
    archive(page, r)

    r = submit(page, Heat="3/8", Terms="0")
    assert r["compatibility"] == "undetermined" and page.is_visible("#fxPin")
    page.screenshot(path=out / "undetermined.png")
    edit(page, Terms="32")
    r = calculate(page, lambda: page.press("#fxTerms", "Control+Enter"))
    assert r["compatibility"] == "excluded"

    def example(name):
        return calculate(page, lambda: page.select_option("#fxPreset", name))

    r = example("exact")
    assert r["exact"] and r["heat"] == ["0.5", "0.5"]
    # A rational exact answer has distinct outward decimals. Re-entering
    # the lower endpoint as an exact measurement must not pass the check.
    r = submit(page, Drop="1/3", Heat="1/54")
    assert r["exact"] and r["compatibility"] == "compatible"
    lo, hi = r["heat"]
    assert Fraction(lo) < Fraction(1, 54) < Fraction(hi)
    assert submit(page, Heat=lo)["compatibility"] == "excluded"
    r = example("open")
    assert r["open"] and r["minimax"]["abs_error"] == r["baseline"]
    assert "開区間" in page.inner_text("#fxKind")
    assert "fx-open" in page.get_attribute("#fxBand", "class")
    for x in ("1/4", "3/4", "-1", "1e+60"):
        r = submit(page, Gamma="2", Rho="1", Drop="1", Heat=x)
        assert r["compatibility"] == "excluded" and not r["inverse_w"]
    r = submit(page, Heat="3/8")
    assert r["inverse_w"] == ["0.5", "0.5"]
    lo, hi = map(Fraction, r["inverse_mach"])
    assert lo**2 < 2 < hi**2
    # Decimal output can round w up to 1. The Mach interval is computed
    # from unrounded endpoints and must stay finite in that case too.
    q = Fraction(3, 4) - Fraction(1, 10**60)
    r = submit(page, Heat=str(q))
    assert r["inverse_w"][1] == "1"
    expected_w = (1 - 1 / (4 * q)) * Fraction(3, 2)
    n2 = 1 / (1 - expected_w)
    lo, hi = map(Fraction, r["inverse_mach"])
    assert lo**2 <= n2 <= hi**2 and lo > 10**29
    r = example("inverse")
    assert r["compatibility"] == "compatible"
    layout(page, out, "inverse")
    archive(page, r)

    for name, value in [
        ("Gamma", "1"),
        ("Rho", "-1"),
        ("Mach", "1"),
        ("Drop", "1/0"),
        ("Terms", "0.5"),
        ("Terms", "257"),
        ("Gamma", "1e64"),
        ("Rho", "1" * 161),
    ]:
        example("known")
        edit(page, **{name: value})
        page.click("#fxRun")
        page.locator("#fxError").wait_for()
        assert page.is_hidden("#fxResults") and page.is_hidden("#fxSave")

    example("known")
    weak = "1." + "0" * 62 + "1"
    r = submit(page, Gamma=weak, Mach=weak)
    assert Fraction(r["input"]["gamma"]) == Fraction(r["input"]["mach"]) > 1
    assert r["correction"][0] == "1" and not r["exact"]
    r = submit(page, Gamma="1.001", Rho="1e63", Drop="1e63", Mach="1e63", Terms="256")
    assert "e+" in r["heat"][0]
    page.click("#fxDetails summary")
    layout(page, out, "large")
    example("known")
    races(page)

    page.keyboard.press("Escape")
    page.locator("#flux").wait_for(state="hidden")
    assert page.is_visible("#thermo")
    assert page.evaluate("document.activeElement.id") == "openFlux"
    assert page.input_value("#ctCSV") == original and page.input_value("#ctT") == "13/7"
    assert page.is_hidden("#ctSave")
    page.set_viewport_size({"width": 320, "height": 800})
    page.screenshot(path=out / "parent.png")
    assert page.locator("#thermo").evaluate("e => e.scrollWidth <= e.clientWidth")
    r = calculate(page, lambda: page.click("#openFlux"))
    assert r["input"]["rho"] == "2"
    submit(page, Gamma="2")
    assert page.locator("#fxRange").evaluate(
        "e => e.getBoundingClientRect().top < innerHeight"
    )
    page.click("#fxClose")
    page.click("#ctClose")
    assert page.inner_text("#total") == history


def run(out, engine):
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
            key = "CAE_CHROME" if engine == "chromium" else "CAE_WEBKIT"
            browser = getattr(api, engine).launch(executable_path=os.getenv(key))
            page = browser.new_page(viewport={"width": 1370, "height": 910})
            errors = []
            page.on("pageerror", lambda error: errors.append(str(error)))
            page.set_default_timeout(12000)
            page.goto(url)
            page.locator("#analysis").click()
            try:
                walk(page, out)
                assert not errors, errors
                print(engine, "shock-heating dialog passed")
            except Exception:
                page.screenshot(path=out / "error.png")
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
    parser.add_argument("--browser", choices=("chromium", "webkit"), default="chromium")
    args = parser.parse_args()
    run(args.output, args.browser)
