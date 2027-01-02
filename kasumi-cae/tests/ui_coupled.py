"""Exercise the three-phase CAE path in a real browser and save the evidence."""

import argparse
import csv
import json
import os
import subprocess
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import urljoin
from zipfile import ZipFile

from playwright.sync_api import sync_playwright
from contact_ui import arrival

ROOT = Path(__file__).resolve().parents[1]


def exercise(page, out, runs):
    failures = []
    page.on("pageerror", lambda exc: failures.append(str(exc)))
    page.on(
        "console",
        lambda msg: failures.append(msg.text[:200]) if msg.type == "error" else None,
    )
    page.set_default_timeout(90000)
    node = page.locator

    def snap(name):
        assert not failures, failures
        assert page.evaluate("document.documentElement.scrollWidth<=window.innerWidth")
        assert node("#result").evaluate("el=>el.scrollWidth<=el.clientWidth")
        page.screenshot(path=out / (name + ".png"))

    def loaded(key, step):
        node(
            "#liveGrid[data-field=" + key + "][data-step='" + str(step) + "']"
        ).wait_for()
        node("#notice").wait_for(state="hidden")
        assert node("#field").input_value() == key
        assert not failures, failures

    def change(index, step):
        node("#frame").evaluate(
            """(slider,x)=>{slider.value=x;slider.dispatchEvent(new Event('input'))}""",
            index,
        )
        loaded("overview", step)

    node("[data-type=coupled]").click()
    assert node("#inputUnits").inner_text() == "無次元"
    node("#preset").select_option("1")
    assert node("input[name=pitch]").is_visible()
    node("#preset").select_option("2")
    assert node("#form input[type=file]").count() == 1
    node("#preset").select_option("0")
    assert not node("input[name=pitch]").is_visible()
    node("#solve").click()
    loaded("overview", 96)
    name = node("#save").get_attribute("href").split("/")[0]
    folder = runs / name
    data = json.loads((folder / "report.json").read_text())
    assert data["quality"]["passed"] and data["quality"]["count"] >= 6
    assert node(".cgLine").count() == 8
    fields = [item[0] for item in data["coupled"]["channels"]]
    assert node("#phases").is_visible()
    assert "区間が0を含み、符号は未確定" in node(".cgNote").inner_text()
    assert node(".cgTable td.cgUncertain", has_text="符号未確定").count() == 1
    assert node("#axis").is_hidden()
    assert node(".cgTable tbody tr").count() == 8
    snap("tank")

    # The visible decimal interval may only be wider than the stored one.
    for row, channel in zip(
        node(".cgTable tbody tr").all(),
        data["coupled"]["samples"][-1]["channels"],
        strict=True,
    ):
        lower, upper = map(
            Q, row.locator("td").nth(2).inner_text().strip("[]").split(", ")
        )
        assert lower <= Q(channel["lo"]) <= Q(channel["hi"]) <= upper
        assert (
            lower <= Q(row.locator("td").nth(1).inner_text().replace(",", "")) <= upper
        )
    # Import the same modules as the application. Exercise a face that
    # would be rounded into the solid if the viewer just multiplied by n.
    assert page.evaluate("""async () => {
      const {frontCoordinate} = await import('./coupled_scene.js');
      for(let n=6;n<=24;n++) for(let x=0;x<=2*n;x++){
        if (frontCoordinate(x/n,n)!==x) return false;
        if (frontCoordinate((x-1e-9)/n,n)>=x) return false;
      }
      return true;
    }""")
    for row in page.evaluate(
        """async samples=>{
       const {estimate}=await import('./coupled.js');
       const {boundText}=await import('./util.js');
       return samples.flatMap(s=>[s.total,...s.channels].map(q=>[
           boundText(q.lo,false,10),boundText(q.hi,true,10),estimate(q),estimate(q,7)]));
    }""",
        data["coupled"]["samples"],
    ):
        low, high, bar, table = (Q(v.replace(",", "")) for v in row)
        assert low <= bar <= high and low <= table <= high
    canvas = node("#viewport")
    canvas.hover()
    node("#probe").wait_for()
    assert "セル" in node("#probe").inner_text()
    before = canvas.screenshot()
    node("#gain").select_option("20")
    assert canvas.screenshot() != before
    assert "20 倍" in node("#phaseNote").inner_text()
    assert node(".cgHead span").inner_text() == "t = 0.5"
    node("#mesh").click()
    snap("displaced")
    node("#gain").select_option("1")
    node("#mesh").click()
    node("#lines").click()
    for key in [*fields, "vorticity", "strain", "velocity_bound", "displacement_bound"]:
        node("#liveGrid [data-reading=" + key + "]").click()
        loaded(key, 96)
        assert node("#legend").is_visible()
        assert (
            node("#liveGrid [data-reading=" + key + "]").get_attribute("aria-pressed")
            == "true"
        )
        assert node("#unit").inner_text()
        if key in ("heat_shock", "heat_slip", "error_time", "velocity_bound"):
            snap(key)
    node("#orbit").click()
    node("#planeBox").wait_for()
    node("#axis").select_option("x")
    node("#at", has_text="x ").wait_for()
    node("#field").select_option("error_iteration")
    loaded("error_iteration", 96)
    snap("section")
    node("#orbit").click()
    node("#deformation").wait_for()
    node(".cgOverview").click()
    loaded("overview", 96)
    node("#lines").click()
    change(0, 0)
    assert node(".cgTotal strong").inner_text() == "0"
    change(24, 72)
    assert "第72段" in node(".cgTableHead h3").inner_text()
    snap("step72")
    node("#play").click()
    node("#liveGrid:not([data-step='72'])").wait_for()
    assert int(node("#liveGrid").get_attribute("data-step")) > 72
    node("#play").click()
    node("#last").click()
    loaded("overview", 96)

    node("[data-tab=encounter]").click()
    grid = data["coupled"]
    assert Q(grid["encounter"]["rational"]) == Q(5560, 12579)
    frame, pixels = arrival(page, grid, snap)
    assert grid["samples"][frame]["step"] == 84
    assert all(s["time"] != grid["encounter"]["time"] for s in grid["samples"])
    frozen = pixels()
    change(0, 0)
    assert pixels() == frozen
    node(".cgBefore").click()
    loaded("overview", 84)
    assert node(".cgBefore").is_disabled()
    assert pixels() == frozen
    node("#last").click()
    loaded("overview", 96)

    node("[data-tab=bound]").click()
    node("#bottom").scroll_into_view_if_needed()
    assert data["coupled"]["theorem"] in node(".cgDetail").inner_text()
    snap("envelope")
    node("[data-tab=coupled]").click()
    node("#bottom").scroll_into_view_if_needed()
    snap("intervals")
    for filename, count in (("coupled-heat.csv", 776), ("coupled-motion.csv", 97)):
        with page.expect_download() as received:
            node("[data-csv='" + filename + "']").click()
        download = received.value
        assert download.suggested_filename == filename
        assert download.path().read_bytes() == (folder / filename).read_bytes()
        with download.path().open(encoding="utf-8-sig", newline="") as f:
            assert len(list(csv.DictReader(f))) == count
    node("#verify").click()
    node("#verify:enabled").wait_for()
    assert "CAEで再計算済み" in node("#verified").inner_text()
    with page.expect_download() as received:
        node("#save").click()
    with ZipFile(received.value.path()) as package:
        for f in (
            "coupled-grid.txt",
            "coupled-contact.npz",
            "coupled-ledger.json",
            "coupled.vtk",
            "fields.npz",
            "receipt.json",
        ):
            assert package.read(f) == (folder / f).read_bytes()
    page.set_viewport_size({"width": 412, "height": 860})
    node("#result").evaluate("el=>el.scrollIntoView()")
    snap("mobile")
    page.set_viewport_size({"width": 1360, "height": 900})
    node("#openHistory").click()
    node("#filter").select_option("coupled")
    node("#past button").first.click()
    loaded("overview", 96)
    assert node("#liveGrid .cgLine").count() == 8
    node("#result").evaluate("el=>el.scrollTop=0")
    snap("history")

    # Open the same result from the home screen without starting another run.
    before = {p.name for p in runs.iterdir() if p.is_dir()}
    node("a.brand").click()
    # The automatic cylinder and this run can have the same creation second.
    label = json.loads((folder / "case.json").read_text())["label"]
    node("#recent button.done").filter(has_text=label).click()
    loaded("overview", 96)
    assert page.url.endswith("analysis.html#case=" + name)
    assert node("#save").get_attribute("href").split("/")[0] == name
    assert {p.name for p in runs.iterdir() if p.is_dir()} == before

    # A deliberate one-iteration stop remains replayable but misses
    # the original engineering limits. Ensure the screen exposes the failure.
    node("#preset").select_option("4")
    node("#label").fill("One pass")
    node("#solve").click()
    node("#title", has_text="One pass").wait_for()
    loaded("overview", 96)
    assert node("#badge.warn").is_visible()
    assert node(".tabs [data-tab=checks].on").is_visible()
    assert node("#panel .miss").count() > 0
    node("#bottom").scroll_into_view_if_needed()
    snap("limited")
    node("#verify").click()
    node("#verify:enabled").wait_for()
    assert "CAEで再計算済み" in node("#verified").inner_text()

    # Reloading a deep link must keep the newly selected run and its verdict.
    latest = node("#save").get_attribute("href").split("/")[0]
    assert latest != name
    assert page.url.endswith("analysis.html#case=" + latest)
    page.reload()
    loaded("overview", 96)
    assert node("#save").get_attribute("href").split("/")[0] == latest
    assert node("#title").inner_text() == "One pass"
    assert node("#badge.warn").is_visible()

    # Removing a result in a second tab invalidates the open export, not its files.
    home = page.context.new_page()
    home.goto(urljoin(page.url, "./"))
    home.locator("#openHistory").click()
    entry = home.locator("#past .entryLine").filter(has_text="One pass")
    entry.locator("[data-tip=履歴から消す]").click()
    entry.wait_for(state="detached")
    home.close()
    node("#save").wait_for(state="hidden", timeout=15000)
    assert node("#save").get_attribute("href") is None
    assert node("#readings").is_hidden()
    assert "履歴から外されました" in node("#title").inner_text()
    assert (runs / "Removed" / latest / "report.json").is_file()
    restore = page.request.post(
        urljoin(page.url, latest + "/restore"), data="", headers={"X-Kasumi": "1"}
    )
    assert restore.ok
    page.reload()
    loaded("overview", 96)
    assert node("#save").get_attribute("href").split("/")[0] == latest
    assert node("#badge.warn").is_visible()
    assert not failures, failures


def run(out, engine):
    out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as tmp, sync_playwright() as api:
        runs = Path(tmp)
        app = subprocess.Popen(
            [ROOT / "build/runtime/bin/python", "cae.py", "serve", "--root", tmp],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            text=True,
        )
        try:
            url = app.stdout.readline().strip()
            browser = getattr(api, engine).launch(
                executable_path=os.getenv(
                    "CAE_WEBKIT" if engine == "webkit" else "CAE_CHROME"
                )
            )
            try:
                context = browser.new_context(viewport={"width": 1512, "height": 982})
                page = context.new_page()
                page.goto(url)
                page.locator("#analysis").click()
                exercise(page, out, runs)
                print(
                    engine,
                    "3D motion, ledger, bounds, playback, replay and exports passed",
                )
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--browser", choices=["chromium", "webkit"], default="chromium")
    args = parser.parse_args()
    run(args.output, args.browser)
