"""Optional functional browser tests. Use a dev Python with Playwright."""

import argparse
import json
import os
import subprocess
from fractions import Fraction
from math import inf, nextafter
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from urllib.parse import urljoin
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
       const {boundText} = await import('./util.js');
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


def test_thermo(page, out):
    """Exercise the independent caloric calculator inside a live CAE project."""
    one = page.locator
    original = one("#total").inner_text()
    one("#openThermo").click()
    save = one("#ctSave")
    save.wait_for()
    assert "36.25735931288" in one("#ctAnswer").inner_text()
    assert "44.74264068712" in one("#ctAnswer").inner_text()
    page.screenshot(path=out / "thermo.png")
    for key, expected in [
        ("lens", "31.5 ± 0.5"),
        ("known", "32 ± 0"),
        ("planes", "13.4 ± 0.4"),
        ("conflict", None),
        ("double", "39.353863470032 ± 3.096504157152"),
    ]:
        one("#ctPreset").select_option(key)
        save.wait_for()
        if expected is None:
            assert "両立しません" in one("#ctAnswer").inner_text()
            assert one("#ctRounding").is_hidden()
            assert one("#ctBand").is_hidden()
        else:
            one("#ctRounding").evaluate("e => e.open = true")
            assert expected in one("#ctOptimal").inner_text()
            assert one("#ctChart svg").is_visible()

    assert "24.099221227184" in one("#ctOptimal").inner_text()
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
    assert "8点" in one("#ctStatus").inner_text()
    assert "31" in one("#ctAnswer").inner_text()
    assert "32" in one("#ctAnswer").inner_text()
    original_size = page.viewport_size
    page.set_viewport_size({"width": 390, "height": 830})
    one("#ctRun").click()
    save.wait_for()
    assert one("#thermo").evaluate("e => e.scrollWidth <= e.clientWidth")
    page.screenshot(path=out / "thermo-phone.png")
    one("#ctClose").click()
    page.set_viewport_size(original_size)
    assert one("#total").inner_text() == original


def test_arc(page, out, submit):
    one = page.locator
    page.set_viewport_size({"width": 1400, "height": 1016})
    one("[data-type=arc]").click()
    assert one("#inputUnits").inner_text() == "無次元"
    submit()
    selector = one("#arcFraction")
    selector.wait_for()
    assert "0.8906488" in one(".arcGrid").inner_text()
    assert "0.8933419770075197" in one(".arcGrid").inner_text()
    saved = one("#summary").inner_text()
    selector.fill("750000")
    assert "0.896035" in one(".arcGrid").inner_text()
    assert "1.55095999" in one(".arcGrid").inner_text()
    assert one("#summary").inner_text() == saved
    one(".arcTrial button").click()
    assert selector.input_value() == "250000"
    one(".arcCuts button").first.click()
    page.wait_for_function("""()=>document.getElementById("at").innerText.includes("上流")
        && document.getElementById("unit").innerText.includes("気体")""")
    one("#panel").scroll_into_view_if_needed()
    page.screenshot(path=out / "arc-cross.png")
    one(".arcCuts button").nth(1).click()
    page.wait_for_function("""()=>document.getElementById("at").innerText.includes("下流")
        && document.getElementById("unit").innerText.includes("圧力")""")
    one("#frame").fill("0")
    page.wait_for_function("()=>document.getElementById('time').innerText==='t = 0'")
    one(".arcCuts button").nth(2).click()
    page.wait_for_function(
        "()=>document.getElementById('unit').innerText.includes('渦度')"
    )
    one("#last").click()
    page.wait_for_function(
        "()=>document.getElementById('time').innerText.includes('全解像度')"
    )
    page.screenshot(path=out / "arc-curl.png")
    one("[data-tab=bound]").click()
    assert one(".arcBounds>div").count() == 3
    assert "0.8933419770075197" in one(".arcBounds").inner_text()
    one("#verify").click()
    page.wait_for_function("() => !document.getElementById('verify').disabled")
    assert "全時刻" in one("#verified").inner_text(), one("#verified").inner_text()
    page.screenshot(path=out / "arc-bounds.png")
    page.set_viewport_size({"width": 390, "height": 844})
    one("[data-tab=arc]").click()
    selector.scroll_into_view_if_needed()
    assert page.evaluate("()=>document.documentElement.scrollWidth<=innerWidth")
    assert page.evaluate("""() => {
        const buttons = document.querySelectorAll('#tabs button:not([hidden]), nav button');
        return [...buttons].every((e) => e.scrollWidth <= e.clientWidth + 1);
    }""")
    page.screenshot(path=out / "arc-phone.png")
    page.set_viewport_size({"width": 1110, "height": 740})


def check_survey_export(page, csv, report):
    """Expiring one tab's URL must not lose its verified table."""
    button = page.locator(".surveyCards button")
    old = urljoin(page.url, report["download"])
    response = page.request.get(old)
    assert response.status == 200
    expected = response.body()
    other = page.context.browser.new_page()
    try:
        other.goto(page.url)
        other.evaluate(
            """async csv => {
              const { request } = await import('./util.js');
              for (let i=0; i<8; ++i)
                await request('survey', JSON.stringify([4+i,8,2]) + '\\n' + csv);
            }""",
            csv,
        )
    finally:
        other.close()
    assert page.request.get(old).status == 404
    with page.expect_download() as rec:
        button.click()
    assert rec.value.suggested_filename == "KASUMI-recovery.csv"
    assert rec.value.path().read_bytes() == expected

    attempts = []

    def record(event):
        attempts.append(event)

    page.on("download", record)

    def deliver(data):
        return lambda route: route.fulfill(**data)

    # Reject an unexpected response, a non-CSV and a different result.
    for url, reply, notice in (
        ("**/recovery.csv", {"status": 204}, "HTTP 204"),
        ("**/recovery.csv", {"content_type": "application/zip", "body": "x"}, "形式"),
        ("**/survey", {"json": {**report, "time": "2"}}, "一致"),
    ):
        page.route(url, deliver(reply), times=1)
        button.click()
        page.locator(".surveySave", has_text=notice).wait_for()
        assert button.is_enabled()
    assert not attempts
    page.remove_listener("download", record)


def test_prices(page, out):
    one = page.locator
    with page.expect_response("**/survey") as response:
        one(".jointIntro button").last.click()
    report = response.value.json()
    assert report["result"]["joint"]["kind"] == "compatible"
    assert report["result"]["mode"] == "stops"
    one(".jointLine[data-component=time]").wait_for()
    assert one(".jointLine[data-component]").count() == 3
    event = one(".jointLine[data-component=time]")
    assert "3.49060219e-5" in event.inner_text()
    assert "0.871%" in event.inner_text()
    assert one(".surveyHeading", has_text="T = 1/20").count()
    assert one(".surveyCards button").is_enabled()
    pack = one(".jointSurvey button")
    for w in (1400, 768, 390, 320):
        page.set_viewport_size({"width": w, "height": 990})
        one(".jointSurvey").scroll_into_view_if_needed()
        assert one("#panel").evaluate("e=>e.scrollWidth<=e.clientWidth")
        assert one(".jointSurvey").evaluate("e=>e.scrollWidth<=e.clientWidth")
        if w in (1400, 390):
            page.screenshot(path=out / f"joint-{w}.png")
    page.set_viewport_size({"width": 1400, "height": 1016})
    with page.expect_download() as archive:
        pack.click()
    assert archive.value.suggested_filename == "KASUMI-survey.zip"
    with ZipFile(archive.value.path()) as z:
        assert not z.testzip()
        assert len(z.namelist()) == 8
        proof = ROOT.parent / "research/proofs/formal/ImpactHullNoisy.lean"
        assert z.read("Proof.lean") == proof.read_bytes()
        assert (
            z.read("observations.csv").decode().splitlines()
            == (ROOT / "examples/arc-noisy.csv").read_text().splitlines()
        )
        assert json.loads(z.read("report.json")) == report["result"]
        assert b"3.490602183750756e-05" in z.read("joint.csv")
    page.route(
        "**/bundle",
        lambda route: route.fulfill(content_type="text/csv", body="corrupt"),
        times=1,
    )
    pack.click()
    one(".surveySave", has_text="ZIP 形式").wait_for()
    assert pack.is_enabled()
    one("[data-mode=thermal]").click()
    assert not one(".jointSurvey").is_visible()
    one(".jointIntro button").first.click()
    one(".jointLine[data-component=shock]").wait_for()
    assert one(".jointLine[data-component]").count() == 8
    assert "丸め前の最適値" in one(".jointBody").text_content()
    one("[data-mode=mixed]").click()


def test_survey(page, out, submit):
    one = page.locator
    page.set_viewport_size({"width": 1400, "height": 1016})
    one("#preset").select_option("4")
    submit()
    one(".arcMaterial[open]").wait_for()
    assert "2.14" in one(".arcMaterial summary").inner_text()
    assert "0.8" in one(".arcMaterial summary").inner_text()
    assert "エントロピー" in one(".arcMaterial").inner_text()
    one("#preset").select_option("5")
    submit()
    saved = one("#summary").inner_text()
    one("[data-tab=survey]").click()
    one(".surveyCancel").wait_for()
    assert one(".surveyLine[data-item]").count() == 8
    assert one(".surveyTrack .negative").count() == 2
    assert one(".surveyTrack .positive").count() == 1
    assert "1.078" in one(".surveyCancel").inner_text()
    one("#panel").scroll_into_view_if_needed()
    page.screenshot(path=out / "survey.png")
    test_prices(page, out)
    one("[data-mode=stops]").click()
    assert one(".surveyLine[data-item]").count() == 3
    one("[data-mode=thermal]").click()
    assert "5/3" in one(".surveyCards").inner_text()
    one("[data-mode=mixed]").click()
    one(".surveyEdit summary").click()
    csv = one(".surveyEdit textarea").input_value()
    assert "replay,1/20,1,64,2" in csv
    with page.expect_download() as obs:
        one(".surveyFile button").nth(1).click()
    assert obs.value.suggested_filename == "arc-mixed.csv"
    assert obs.value.path().read_text(encoding="utf-8-sig") == csv
    one(".surveyEdit textarea").fill("")
    with page.expect_file_chooser() as fc:
        one(".surveyFile button").first.click()
    fc.value.set_files(obs.value.path())
    page.wait_for_function(
        "() => document.querySelector('.surveyEdit textarea').value.includes('replay')"
    )
    for i, v in enumerate(("1000000", "1000000", "32")):
        one(".surveyTarget input").nth(i).fill(v)
    with page.expect_response("**/survey") as report:
        one(".surveyTarget button").click()
    page.wait_for_function(
        "() => document.querySelector('.surveyStatus').textContent.includes('更新しました')"
    )
    assert "1,000,000" in one(".surveyCards").inner_text()
    assert "e-235" in one("[data-item=iteration]").inner_text()
    check_survey_export(page, csv, report.value.json())
    with page.expect_download() as rec:
        one(".surveyCards button").click()
    saved_rows = rec.value.path().read_text(encoding="utf-8-sig")
    assert "iteration," in saved_rows
    assert "conditional,compatible,mixed,1/20,1000000,1000000,32" in saved_rows
    assert "同時に満たす値" in one(".surveyConsistent").inner_text()
    assert one("#summary").inner_text() == saved

    # An edit while the fresh CSV is in flight must cancel this save too.
    def edit_before_delivery(route):
        response = route.fetch()
        payload = response.body()
        assert response.ok and b"iteration," in payload
        one(".surveyTarget input").first.fill("17")
        route.fulfill(response=response, body=payload)

    unexpected = []

    def watch(event):
        unexpected.append(event)

    page.on("download", watch)
    page.route("**/recovery.csv", edit_before_delivery, times=1)
    with page.expect_request_finished(
        lambda req: req.url.endswith("/recovery.csv")
    ) as attempt:
        one(".surveyCards button").click()
    assert attempt.value.response().ok
    assert one(".surveyCards button").is_disabled()
    one(".surveyEdit textarea").fill("not a CSV")
    assert one(".surveyCards button").is_disabled()
    one(".surveyEdit summary").click()
    assert one(".surveyStatus").is_visible()
    assert "更新前" in one(".surveyStatus").inner_text()
    one(".surveyEdit summary").click()
    one(".surveyTarget button").click()
    page.wait_for_function(
        "() => document.querySelector('.surveyStatus').textContent.includes('列名')"
    )
    one(".surveyEdit summary").click()
    assert one(".surveyStatus.failed").is_visible()
    assert one(".surveyCards button").is_disabled()
    assert not unexpected
    page.remove_listener("download", watch)
    one(".surveyEdit summary").click()
    one(".surveyFile button").last.click()
    assert one(".surveyTarget input").last.input_value() == "2"
    damaged = csv.replace(csv.splitlines()[1], "flat,1/20,,,,-40,0")
    one(".surveyEdit textarea").fill(damaged)
    with page.expect_response("**/survey") as rejected:
        one(".surveyTarget button").click()
    assert rejected.value.json()["download"] is None
    one(".surveyCards .arcWarning").wait_for()
    assert not one(".surveyCards button").count()
    assert not one(".jointLine[data-component]").count()
    with page.expect_download() as archive:
        one(".jointSurvey button").click()
    with ZipFile(archive.value.path()) as z:
        assert b"theorem excluded " in z.read("Proof.lean")
        assert len(z.read("joint.csv").splitlines()) == 1
    one(".surveyFile button").last.click()
    page.set_viewport_size({"width": 390, "height": 844})
    duration = "1" + 39 * "0" + "1/2" + 41 * "0"
    one(".surveyEdit textarea").fill(csv.replace("1/20", duration))
    one(".surveyTarget button").click()
    one(".surveyHeading", has_text=duration).wait_for()
    assert one("#panel").evaluate("e=>e.scrollWidth<=e.clientWidth")
    one(".surveyFile button").last.click()
    assert one("#panel").evaluate("e=>e.scrollWidth<=e.clientWidth")
    assert page.evaluate("()=>document.documentElement.scrollWidth<=innerWidth")
    one(".surveyControls").scroll_into_view_if_needed()
    page.screenshot(path=out / "survey-phone.png")


def walk(page, out, short):
    failures = []
    page.on("pageerror", lambda exc: failures.append(str(exc)))
    page.on(
        "console",
        lambda m: failures.append(m.text[:200]) if m.type == "error" else None,
    )
    page.set_default_timeout(120000)
    one = page.locator

    def enable(where):
        one(where).first.wait_for(state="visible")

    def snap(name):
        page.screenshot(path=out / (name + ".png"))

    def ready():
        enable("#summary strong")
        enable("#unit:not(:empty)")
        one("#notice").wait_for(state="hidden")
        if failures:
            raise RuntimeError(failures)
        print(
            one("#title").inner_text(),
            one("#summary").inner_text().replace("\n", " "),
            one("#badge").inner_text(),
            flush=True,
        )

    def submit():
        n = int(one("#total").inner_text().split()[0])
        one("#solve").click()
        page.wait_for_function(
            "n=>parseInt(document.getElementById('total').innerText)>n || !document.getElementById('error').hidden || !document.getElementById('progressArea').hidden",
            arg=n,
        )
        if one("#error").is_visible():
            raise RuntimeError(one("#error").inner_text())
        page.wait_for_function(
            "() => !document.getElementById('readings').hidden || (!document.getElementById('progressArea').hidden && document.getElementById('progress').hidden)"
        )
        if one("#progressArea").is_visible():
            raise RuntimeError(one("#stage").inner_text())
        ready()

    ready()
    test_decimal_bounds(page)
    snap("cylinder")
    one("#viewport").hover(position={"x": 230, "y": 145})
    enable("#probe")
    one("#mesh").click()
    one("[data-tab=bound]").click()
    enable("#panel h3")
    one("#panel").scroll_into_view_if_needed()
    assert "中点での丸め方に対する感度" in one("#panel").inner_text()
    snap("bounds")
    test_thermo(page, out)
    one("#verify").click()
    page.wait_for_function("() => !document.getElementById('verify').disabled")
    if "2種類" not in one("#verified").inner_text():
        raise RuntimeError(one("#verified").inner_text())
    one("[data-tab=graphs]").click()
    enable("#curve")
    with page.expect_download() as event:
        one("#save").click()
    with ZipFile(event.value.path()) as z:
        if (
            "flow.vtu" not in z.namelist()
            or "receipt.json" not in z.namelist()
            or z.testzip()
        ):
            raise RuntimeError("Incomplete results ZIP")
    one("#openHistory").click()
    enable("#past button")
    one("#closeHistory").click()
    one("[data-type=pipe]").click()
    one("[name=shape]").select_option("duct")
    one("[name=resolution]").fill("3")
    submit()
    one("#axis").select_option("y")
    one("#slice").press("ArrowRight")
    page.wait_for_function(
        "() => document.getElementById('at').innerText.startsWith('y ')"
    )
    snap("pipe")
    page.set_viewport_size({"width": 1110, "height": 740})
    one("[data-type=aero]").click()
    one("#preset").select_option("2")
    submit()
    one("#orbit").click()
    page.wait_for_function(
        "() => document.getElementById('unit').innerText.includes('表面')"
    )
    one("#mesh").click()
    one("#viewport").hover()
    page.mouse.down()
    page.mouse.move(590, 400, steps=5)
    page.mouse.up()
    snap("orbit")
    one("#orbit").click()
    if short:
        return
    one("[data-type=thermal]").click()
    one("#preset").select_option("3")
    submit()
    snap("thermal")
    one("[data-tab=config]").click()
    conditions = one("#panel").inner_text()
    assert (
        "両壁温度" in conditions
        and "入口温度" not in conditions
        and "設定温度" not in conditions
    )
    one("[data-type=water]").click()
    one("#preset").select_option("1")
    one("[name=mesh]").select_option("1")
    one("[name=duration]").fill("0.04")
    one("[name=frames]").fill("3")
    submit()
    one("#play").click()
    page.wait_for_function(
        "() => !document.getElementById('time').innerText.includes('全解像度')"
    )
    one("#play").click()
    snap("water")
    one("[data-type=shock]").click()
    submit()
    snap("shock")
    # A dormant out-of-range wedge angle must not break the tube.
    one("[name=angle]").fill("50")
    one("[name=case]").select_option("tube")
    submit()
    assert float(one("[name=angle]").input_value()) == 15
    one("#preset").select_option("1")
    submit()
    one("#preset").select_option("2")
    one("[name=nx]").fill("64")
    submit()
    snap("vortex")
    one("[data-type=impact]").click()
    one("#preset").select_option("1")
    assert one("#inputUnits").inner_text() == "無次元"
    assert not one("[name=density]").is_visible()
    submit()
    enable(".impactDiagram svg")
    page.wait_for_function("""() => {
        const mark = document.getElementById('impactTrace');
        return mark && +mark.getAttribute('y1') === 22 && +mark.getAttribute('y2') === 22;
    }""")
    page.set_viewport_size({"width": 1400, "height": 1016})
    one("#panel").scroll_into_view_if_needed()
    snap("impact")
    one("[data-impact-step='8']").click()
    page.wait_for_function(
        "() => document.getElementById('time').innerText === 't = 0'"
    )
    one("#field").select_option("vorticity")
    page.wait_for_function(
        "() => document.getElementById('unit').innerText.includes('渦度')"
    )
    one("[data-impact-step='16']").click()
    page.wait_for_function(
        "() => document.querySelector('[data-impact-step=\"16\"]').getAttribute('aria-pressed') === 'true'"
    )
    one("#followLiquid").click()
    page.wait_for_function(
        "() => document.getElementById('at').innerText.startsWith('x ')"
    )
    assert one("#followLiquid").get_attribute("aria-pressed") == "true"
    one("[data-impact-step='8']").click()
    page.wait_for_function(
        "() => document.getElementById('time').innerText === 't = 0'"
    )
    assert one("#followLiquid").get_attribute("aria-pressed") == "true"
    one("#axis").select_option("z")
    page.wait_for_function(
        "() => document.getElementById('at').innerText.startsWith('z ')"
    )
    assert one("#followLiquid").get_attribute("aria-pressed") == "false"
    one("[data-tab=sensors]").click()
    assert "正値を確認" in one("#panel").inner_text()
    assert "粘性と滑りの和" in one("#panel").inner_text()
    one("#panel").scroll_into_view_if_needed()
    snap("impact-flux")
    one("[data-tab=inference]").click()
    enable(".impactPair")
    assert "0.236404" in one(".impactPair").inner_text()
    assert one(".impactDetails").first.locator("span").count() == 2
    assert one(".impactDetails").last.locator("span").count() == 1
    one("#panel").scroll_into_view_if_needed()
    snap("impact-inverse")
    one("[data-tab=bound]").click()
    assert "反復" in one("#panel").inner_text()
    assert "保存時の丸め誤差上限" in one("#panel").inner_text()
    one("#panel").scroll_into_view_if_needed()
    snap("impact-bounds")
    one("#verify").click()
    page.wait_for_function("() => !document.getElementById('verify').disabled")
    assert "全時刻" in one("#verified").inner_text(), one("#verified").inner_text()
    one("#preset").select_option("2")
    one("[name=observation]").select_option("manual")
    one("[name=gauge1]").fill("0")
    one("[name=noise]").fill("0")
    submit()
    enable(".impactEmpty")
    page.set_viewport_size({"width": 412, "height": 860})
    snap("impact-empty")
    test_arc(page, out, submit)
    test_survey(page, out, submit)
    page.set_viewport_size({"width": 1110, "height": 740})
    for i, asset in [(4, "lens.csv"), (5, "bevel.obj")]:
        one("[data-type=aero]").click()
        one("#preset").select_option(str(i))
        one("input[type=file]").set_input_files(ROOT / "examples" / asset)
        submit()
        if i == 5:
            one("#orbit").click()
        snap("import" + str(i))
    one("[data-type=pipe]").click()
    one("#preset").select_option("1")
    one("#study").check()
    one("#solve").click()
    enable("#series")
    page.wait_for_function(
        "() => document.querySelectorAll('#series button').length===3 && document.querySelector('#series p')"
    )
    one("#series button").last.click()
    ready()
    snap("series")
    page.set_viewport_size({"width": 412, "height": 860})
    snap("compact")
    if failures:
        raise RuntimeError(failures)


def run(out, short):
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
            browser = api.chromium.launch(executable_path=os.getenv("CAE_CHROME"))
            page = browser.new_page(viewport={"width": 1370, "height": 912})
            page.goto(url)
            page.locator("#analysis").click()
            try:
                walk(page, out, short)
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
    parser.add_argument("--short", action="store_true")
    args = parser.parse_args()
    run(args.output, args.short)
