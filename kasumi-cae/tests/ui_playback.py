"""Open a generated playback HTML from disk, allowing only that one request."""

import argparse
import json
import os
from fractions import Fraction as Q
from pathlib import Path

from playwright.sync_api import sync_playwright
from contact_ui import arrival


def interval(row, expected):
    value, text, sign = row
    lo, hi = map(Q, text.strip("[]").split(", "))
    assert lo <= Q(expected["lo"]) <= Q(expected["hi"]) <= hi
    assert lo <= Q(value.replace(",", "")) <= hi
    if sign is not None:
        direction = (
            "正"
            if expected["lo"] > 0
            else "負"
            if expected["hi"] < 0
            else "ゼロ"
            if expected["lo"] == expected["hi"] == 0
            else "符号未確定"
        )
        assert sign == direction


def check_readings(page, sample):
    entries = page.locator("button.entry").evaluate_all(
        """items => items.map(b => ['b', '.interval', 'small'].map(
            selector => b.querySelector(selector).textContent))"""
    )
    assert len(entries) == 8
    for k, (entry, data) in enumerate(zip(entries, sample["channels"], strict=True)):
        if k < 5 and entry[2] == "非負":
            assert data["lo"] == 0 < data["hi"]
            entry[2] = None
        interval(entry, data)
    values = page.evaluate(
        """() => Object.fromEntries(
        ['total','sum','radius','net','center','stopped','velocity','displacement']
        .map(id => [id,document.getElementById(id).textContent]))"""
    )
    interval((values["sum"], values["total"], None), sample["total"])
    assert Q(values["center"]) == Q(str(sample["total"]["value"]))
    assert Q(values["stopped"]) == Q(str(sample["stopped"]))
    assert Q(values["radius"]) >= Q(sample["total"]["radius"])
    assert Q(values["net"]) >= Q(sample["net_error"])
    for key in ("velocity", "displacement"):
        assert Q(values[key]) >= Q(sample["reported"][key])


def exercise(page, uri, report, out, engine):
    errors, requests = [], []
    page.on("pageerror", lambda exc: errors.append(str(exc)))
    page.on(
        "console", lambda m: errors.append(m.text[:250]) if m.type == "error" else None
    )
    page.on("request", lambda r: requests.append(r.url))
    # WebKit's offline mode disallows the file URL itself. Reject every
    # request except the original file on both engines, including local URLs.
    page.route(
        "**/*",
        lambda route: route.continue_() if route.request.url == uri else route.abort(),
    )
    page.set_default_timeout(15000)
    page.goto(uri)
    page.context.set_offline(True)
    node = page.locator
    canvas = node("#viewport")
    slider = node("#frame")
    grid = report["coupled"]
    samples = grid["samples"]
    last = len(samples) - 1

    def shown(i, key="overview"):
        step = samples[i]["step"]
        node(f"#viewport[data-step='{step}'][data-field='{key}']").wait_for()
        assert slider.input_value() == str(i)
        assert node("#field").input_value() == key
        assert not errors, errors

    def seek(i):
        slider.evaluate("(s,i)=>{s.value=i;s.dispatchEvent(new Event('input'))}", i)
        shown(i)

    def pixels():
        return canvas.evaluate(
            """c => {
            const p = c.getContext('2d').getImageData(0,0,c.width,c.height).data;
            const sample = [];
            for(let i=0;i<p.length;i+=356) sample.push(p[i],p[i+1],p[i+2]);
            return sample;
            }"""
        )

    def snap(name):
        assert not errors, errors
        assert requests == [uri], requests
        assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
        clipped = node(
            ".entry,.detail,.ledger,.motion>*,.timeline,.balance div,.toolbar,.cgSite,.cgSignals div,.cgAtHeat div"
        ).evaluate_all(
            "nodes=>nodes.filter(n=>n.scrollWidth>n.clientWidth).map(n=>n.outerHTML.slice(0,90))"
        )
        assert not clipped, clipped
        # During WebKit screenshots Playwright appends an empty 'body {}'
        # stylesheet to synchronize animations. CSP must continue to block it.
        page.evaluate(
            """() => {
            window.shot = [];
            window.observer = new MutationObserver(records => {
              for(const r of records) for(const a of r.addedNodes)
                if(a.nodeName === 'STYLE') window.shot.push(a.textContent);
            });
            window.observer.observe(document.head,{childList:true});
            }"""
        )
        page.screenshot(path=out / (name + ".png"), caret="initial")
        injected = page.evaluate(
            "() => { window.observer.disconnect(); return window.shot; }"
        )
        if injected:
            assert engine == "webkit" and injected == ["body {}"]
            assert len(errors) == 1 and errors[0].startswith(
                "Refused to apply a stylesheet"
            ), errors
            errors.clear()
        assert not errors, errors

    shown(last)
    assert node("#digest").inner_text()
    assert node("#missed").is_hidden() == report["quality"]["passed"]
    assert int(slider.get_attribute("max")) + 1 == len(report["frames"])
    snap("overview")
    initial = pixels()
    canvas.hover()
    node("#probe").wait_for()
    assert "セル" in node("#probe").inner_text()
    box = canvas.bounding_box()
    x, y = box["x"] + box["width"] / 2, box["y"] + box["height"] / 2
    page.mouse.move(x, y)
    page.mouse.down()
    page.mouse.move(x + 70, y + 25)
    page.mouse.up()
    assert pixels() != initial
    node("#fit").click()
    assert pixels() == initial
    node("#gain").select_option("20")
    assert "20 倍" in node("#hint").inner_text()
    node("#mesh").click()
    assert pixels() != initial
    snap("displaced")
    node("#gain").select_option("1")
    node("#mesh").click()

    for key in [
        *(k for k, _ in grid["channels"]),
        "vorticity",
        "strain",
        "velocity_bound",
        "displacement_bound",
    ]:
        button = node(f"button[data-field={key}]")
        button.click()
        shown(last, key)
        assert button.get_attribute("aria-pressed") == "true"
        assert node("#legend").is_visible() and node("#phases").is_hidden()
        assert pixels() != initial
        if key in ("heat_shock", "error_iteration", "velocity_bound", "vorticity"):
            snap(key)
    node("#overview").click()
    seen = set()
    for i, sample in enumerate(samples):
        seek(i)
        check_readings(page, sample)
        seen.add(tuple(pixels()))
    assert len(seen) > 1
    # Multiple input events in one task must leave the last frame selected.
    slider.evaluate(
        """s => {
          for (const i of [0,s.max,1]) {
            s.value=i; s.dispatchEvent(new Event('input'))
          }
        }"""
    )
    shown(1)
    node("#last").click()
    shown(last)
    node("#play").click()
    node(f"#viewport:not([data-step='{samples[last]['step']}'])").wait_for()
    node("#play").click()
    assert node("#play").get_attribute("aria-pressed") == "false"
    node("#play").click()
    node("#play[aria-pressed='false']").wait_for(timeout=90000)
    shown(last)
    site = report["coupled"]["encounter"]
    if site:
        frame, contact_pixels = arrival(page, grid, snap)
        frozen = contact_pixels()
        seek(frame)
        plain = pixels()
        seek(0 if frame else last)
        assert frozen == contact_pixels()
        node(".cgBefore").click()
        shown(frame)
        assert node(".cgBefore").is_disabled()
        assert frozen == contact_pixels()
        assert pixels() == plain
        seek(last)
    else:
        assert "至りません" in node(".cgSite").inner_text()
        assert not node(".cgSite button").count()
    for width, height in [(1240, 768), (390, 844), (320, 766)]:
        page.set_viewport_size({"width": width, "height": height})
        snap("screen-" + str(width))
    node("button[data-field=error_time]").click()
    shown(last, "error_time")
    snap("mobile-error")
    node(".ledger").scroll_into_view_if_needed()
    snap("mobile-intervals")
    assert requests == [uri] and not errors, (requests, errors)


def run(folder, html, out, engine):
    report = json.loads((folder / "report.json").read_text())
    out.mkdir(parents=True, exist_ok=True)
    with sync_playwright() as api:
        key = "CAE_CHROME" if engine == "chromium" else "CAE_WEBKIT"
        browser = getattr(api, engine).launch(executable_path=os.getenv(key))
        try:
            page = browser.new_page(viewport={"width": 1450, "height": 902})
            try:
                exercise(page, html.resolve().as_uri(), report, out, engine)
            except Exception:
                page.screenshot(path=out / "error.png")
                raise
        finally:
            browser.close()
    print(
        engine, len(report["frames"]), "offline frames, intervals and controls passed"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("html", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--browser", choices=("chromium", "webkit"), default="chromium")
    args = parser.parse_args()
    run(args.folder, args.html, args.output, args.browser)
