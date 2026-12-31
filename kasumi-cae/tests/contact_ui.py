"""Shared assertions for native-server and single-file arrival views."""

from fractions import Fraction as Q


def arrival(page, grid, snap):
    node = page.locator
    site = grid["encounter"]
    canvas = node(".cgContact[data-ready=true]")
    canvas.wait_for()
    assert site["rational"] in node(".cgInstant").inner_text()
    assert (
        float(canvas.get_attribute("data-time"))
        == float(Q(site["rational"]))
        == site["time"]
    )
    assert node(".cgSignals [data-signal]").count() == 6
    for key in ("elevation", "vertical", "strain", "curl", "velocity", "power"):
        b = node("[data-signal=" + key + "] output").inner_text()
        lo, hi = map(Q, b.strip("[]").split(", "))
        assert lo <= Q(site[key]["lo"]) <= Q(site[key]["hi"]) <= hi
        assert hi < 0 or lo > 0
    rotation = site["rotation"]
    assert (
        node(".cgRotation").get_attribute("data-confirmed")
        == str(rotation["confirmed"]).lower()
    )
    if rotation["gas"]:
        for key in ("start", "arrival"):
            band = node("[data-discriminant=" + key + "]").inner_text()
            lo, hi = map(Q, band.strip("[]").split(", "))
            assert lo <= Q(rotation[key]["lo"]) <= Q(rotation[key]["hi"]) <= hi
            if rotation["confirmed"]:
                assert hi < 0
    else:
        assert not node(".cgRotation output").count()
    assert node(".cgAtHeat [data-heat]").count() == 5
    for (name, _), (a, b) in zip(grid["channels"][:5], site["heat"], strict=True):
        band = node(".cgAtHeat [data-heat=" + name + "] output").inner_text()
        lo, hi = map(Q, band.strip("[]").split(", "))
        assert 0 < lo <= Q(a) <= Q(b) <= hi
    node(".cgSite").evaluate("s=>s.scrollIntoView({block:'center'})")
    snap("observations")

    def pixels():
        return canvas.evaluate("""c=>{
          const p = c.getContext('2d').getImageData(0,0,c.width,c.height).data;
          const sample = [];
          for(let i=0;i<p.length;i+=372) sample.push(p[i],p[i+1],p[i+2]);
          return sample;
        }""")

    plain = pixels()
    assert len(set(plain)) > 45
    canvas.press("ArrowRight")
    assert pixels() != plain
    snap("locations")
    canvas.press("Home")
    assert pixels() == plain
    before = max(i for i, s in enumerate(grid["samples"]) if s["time"] < site["time"])
    assert str(grid["samples"][before]["step"]) in node(".cgBefore").inner_text()
    return before, pixels
