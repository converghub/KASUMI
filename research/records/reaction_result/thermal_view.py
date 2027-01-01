"""Build the offline, interactive three-layer comparison from both thermal runs."""

import json
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, localcontext
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def bounds(pair, places, scale=0):
    """Round outward in decimal. Profiling plots keep the full input too."""
    with localcontext() as ctx:
        ctx.prec = 100
        lo, hi = map(Decimal, pair)
        if lo == hi == 0:
            return "0"
        if not lo <= hi:
            raise ValueError(pair)
        step = Decimal(1).scaleb(-places)
        a = lo.scaleb(scale).quantize(step, rounding=ROUND_FLOOR)
        b = hi.scaleb(scale).quantize(step, rounding=ROUND_CEILING)
        return f"[{a:+f}, {b:+f}]".replace("-", "−")


def limits(series):
    """Outward axis ticks, with a common zero included in every panel."""
    low = min(Decimal(0), *(Decimal(pair[0]) for pair in series))
    high = max(Decimal(0), *(Decimal(pair[1]) for pair in series))

    def tick(v, direction):
        if not v:
            return "0"
        return str(v.quantize(Decimal(1).scaleb(v.adjusted() - 2), rounding=direction))

    return [tick(low, ROUND_FLOOR), tick(high, ROUND_CEILING)]


def check_signs(data):
    """Ensure that the narrative and heat axis describe the current record."""

    def sign(pair):
        low, high = map(Decimal, pair)
        return 1 if low > 0 else -1 if high < 0 else 0

    heat = data["heat_change"]
    if not (
        all(
            -20 <= Decimal(a) * 10**6 <= Decimal(b) * 10**6 <= 60
            for a, b in heat.values()
        )
        and all(Decimal(x) == 0 for x in heat["shock"])
        and all(sign(heat[k]) == 1 for k in ("fluid", "solid"))
        and all(sign(heat[k]) == -1 for k in ("drag", "slip"))
    ):
        raise ValueError("Review heat change labels and scale")
    faces = (
        "gas_at_water",
        "water_at_gas",
        "water_at_solid",
        "solid_at_water",
        "water_solid_traction",
    )
    for time, expected in [("1", [1, 1, 1, 1, -1]), ("1/2", [1, -1, -1, 1, 1])]:
        if [sign(data["hot_minus_frozen"][time][face]) for face in faces] != expected:
            raise ValueError("Review interface change labels")


def front(data):
    """Keep the true shock location separate from the adjacent mesh nodes."""
    curl = data["curl"]
    n = data["cells"]
    left, right = map(Fraction, curl["y"])
    j = int(left * n)
    if not (
        curl["time"] == data["profile"]["time"]
        and Fraction(87, 100) < left <= right < Fraction(925, 1000)
        and j < left * n <= right * n < j + 1
        and n % 100 == 0
        and n % 16 == 0
    ):
        raise ValueError("Check shock location, node and time alignment")
    for mode in ("hot", "frozen"):
        downstream_hi = Fraction(curl[mode]["downstream"][1])
        upstream_lo, upstream_hi = map(Fraction, curl[mode]["upstream"])
        if not downstream_hi < upstream_lo <= upstream_hi < 0:
            raise ValueError("Review vorticity ordering")
    delta = "hot_minus_frozen"
    modes = ("hot", "frozen", delta)
    for mode in modes:
        a, b = map(Fraction, curl["stencil"][mode])
        c, d = map(Fraction, curl["memory"][mode])
        if (max(a, c), min(b, d)) != tuple(map(Fraction, curl[mode]["upstream"])):
            raise ValueError("Vorticity does not match the intersection")
        if mode == delta and not (a <= 0 <= b and c <= d < 0):
            raise ValueError("Review comparison of vorticity methods")
    for pair in curl[delta].values():
        if not -Fraction(5, 10**7) < Fraction(pair[0]) <= Fraction(pair[1]) < 0:
            raise ValueError("Review thermal effect on vorticity")
    return {
        "cell": j,
        "y": curl["y"],
        "location": {key: bounds(curl[key], 8) for key in ("X", "stretch", "y")},
        "values": {
            mode: {
                side: bounds(curl[mode][side], 3, 7)
                if mode == delta
                else bounds(curl[mode][side], 9)
                for side in ("upstream", "downstream")
            }
            for mode in modes
        },
        "methods": {
            method: [
                bounds(curl[method][mode], 3, 7)
                if mode == delta
                else bounds(curl[method][mode], 7)
                for mode in modes
            ]
            for method in ("stencil", "memory")
        },
    }


def geometry(data, filename="thermal.vtk"):
    """Read deformed corners and outward bounds from the archived mesh."""
    lines = (ROOT / filename).read_text().splitlines()
    positions = {line: i for i, line in enumerate(lines) if line.startswith("SCALARS ")}

    def index(heading):
        return next(i for i, row in enumerate(lines) if row.startswith(heading + " "))

    def field(name):
        return float(lines[index(name) + 1])

    if (
        field("time") != float(Fraction(data["profile"]["time"]))
        or field("cells_per_layer") != data["cells"]
    ):
        raise ValueError("Mesh and profile disagree")
    start = index("POINTS")
    n = int(lines[start].split()[1])
    points = [
        list(map(float, line.split()[:2])) for line in lines[start + 1 : start + n + 1]
    ]
    start = index("CELLS")
    nc = int(lines[start].split()[1])

    def scalar(key, i):
        return Decimal.from_float(
            float(
                lines[
                    positions[
                        "SCALARS "
                        + key
                        + (" int 1" if key == "material" else " double 1")
                    ]
                    + 2
                    + i
                ]
            )
        )

    def shift(key, i):
        with localcontext() as ctx:
            ctx.prec = 150
            mid = scalar(key, i)
            rad = scalar(key + "_radius", i)
            return mid - rad, mid + rad

    groups = {}
    for i, line in enumerate(lines[start + 1 : start + nc + 1]):
        size, *indices = map(int, line.split())
        if size != 8 or len(indices) != size:
            raise ValueError("Expected hexahedra")
        key = int(scalar("material", i))
        part = groups.setdefault(key, {"start": i, "corners": [points[indices[0]]]})
        if part["corners"][-1] != points[indices[0]]:
            raise ValueError("Disconnected mesh inside a layer")
        part["corners"].append(points[indices[4]])
    if list(groups) != [1, 2, 3] or nc != 3 * data["cells"] + 2:
        raise ValueError("Expected three layers with two inserted wave fronts")
    traces = []
    for k in (2, 3):
        i = groups[k]["start"]
        left, right = shift("shift_right", i - 1), shift("shift_left", i)
        if not (left[1] < right[0] or right[1] < left[0]):
            raise ValueError("Could not separate slip traces")
        traces.append([bounds(pair, 6) for pair in (left, right)])
    return {
        "layers": [part["corners"] for part in groups.values()],
        "traces": traces,
        "shock": field("water_shock_x"),
        "front": field("solid_front_x"),
        "count": nc,
    }


def rounded(x, places, rounding):
    return format(
        Decimal(x).quantize(Decimal(1).scaleb(-places), rounding=rounding), "f"
    )


def normal_motion(data, base):
    """Validate the time grid before connecting the chart and the mesh."""
    n = base["cells"]
    profile = data["profile"]
    rows = data["history"]
    curl = data["curl"]
    if (
        data["cells"] != n
        or data["branch"] != "direct"
        or data["gain"] != ["1", "1"]
        or data["pressure"] != base["pressure"]
        or data["impact_time"] != base["impact_time"]
        or profile["time"] != base["profile"]["time"]
        or profile["x"] != base["profile"]["x"]
        or curl["time"] != profile["time"]
        or curl["origin"] != base["curl"]["X"]
        or n % 16
        or curl["shift"] != rows[n // 16]["shift"]
        or len(rows) != n + 1
    ):
        raise ValueError("Two experiments must use the same release, mesh and probe")
    for k in ("balance", "work_balance"):
        a, b = map(Fraction, data[k])
        if not a <= 0 <= b:
            raise ValueError("Balance enclosure missed zero")
    if not (
        Fraction(curl["right"][1]) < Fraction(curl["left"][0]) < 0
        and all(Fraction(x) > 0 for x in curl["reduction_lower"].values())
        and Fraction(data["rate_drop"][0]) > 0
        and all(Fraction(x[0]) > 0 for x in rows[-1]["heat"].values())
    ):
        raise ValueError("Review pressure-work results")
    series = {}
    for i, row in enumerate(rows):
        if Fraction(row["time"]) != Fraction(i, n):
            raise ValueError("Unexpected pressure observation time")
        for key, box in (row | row["heat"]).items():
            if key not in ("time", "heat"):
                series.setdefault(key, []).append(box)

    # Display decimals are prepared by directed rounding before JSON serialization.
    # The browser uses binary64 only to draw indicative lines and interval bands.
    return {
        "series": {
            k: {
                "radius": rounded(data["time_radius"][k], 10, ROUND_CEILING),
                "values": [[float(x) for x in pair] for pair in v],
                "labels": [
                    bounds(pair, 9 if k in ("kinetic", "shift") else 7) for pair in v
                ],
            }
            for k, v in series.items()
        },
        "time": [r["time"] for r in rows],
        "hit": float(data["impact_time"][0]),
        "mesh": geometry(data, "piston.vtk"),
        "curl": {
            "upstream": bounds(curl["left"], 9),
            "downstream": bounds(curl["right"], 9),
            "position": bounds(curl["position"], 10),
            "minimum": [
                rounded(Decimal(curl["reduction_lower"][side]) * 10**6, 4, ROUND_FLOOR)
                for side in ("left", "right")
            ],
        },
        "totals": {
            "仕事の積分": bounds(data["work"], 9),
            "運動エネルギーと仕事の差": bounds(data["work_balance"], 9),
            "全エネルギーの収支残差": bounds(data["balance"], 8),
            "緩和率の低下量 × 10⁷": bounds(data["rate_drop"], 4, 7),
            "横速度の誤差半径": "≤ " + rounded(data["ray_radius"], 9, ROUND_CEILING),
            "せん断応力の誤差半径": "≤ "
            + rounded(data["traction_radius"], 9, ROUND_CEILING),
        },
    }


def surface_order(piston):
    """Retain all archived digits for the exclusion test in the browser."""
    data = json.loads((ROOT / "piston_order.json").read_text())
    off, on = data["without_work"], data["with_work"]
    a, b = map(Fraction, on["direct"])
    c, d = map(Fraction, piston["history"][-1]["surface"])
    if not (
        data["cells"] == piston["cells"] == 400
        and data["T"] == "1"
        and data["gain"] == ["0", "1"]
        and data["intermediate"] == ["0.6", "0.601"]
        and data["reversal_certified"]
        and a <= c <= d <= b < Fraction(on["split"][0])
        and Fraction(off["split"][1]) < Fraction(off["direct"][0])
        and 0 < 2 * Fraction(on["half_gap_lower"]) <= Fraction(on["split"][0]) - b
    ):
        raise ValueError("Review branch ordering and measurement ranges")
    for source in (off, on):
        for key in ("direct", "split"):
            for value in source[key]:
                if (
                    str(Decimal(value)) != value
                    or (Fraction(value) * 10**24).denominator != 1
                ):
                    raise ValueError("Expected positions at 24 decimal places or fewer")
            source[key + "_label"] = bounds(source[key], 8)
    data["margin"] = rounded(on["half_gap_lower"], 9, ROUND_FLOOR)
    return data


def extract():
    data = json.loads((ROOT / "thermal.json").read_text())
    check_signs(data)
    profile = data["profile"]
    n = data["cells"]
    if profile["time"] != "1/16":
        raise ValueError("Expected the archived profile at t = 1/16")
    if profile["x"] != [str(Fraction(i, n)) for i in range(n + 1)]:
        raise ValueError("Expected equally spaced nodes")
    piston = json.loads((ROOT / "piston.json").read_text())
    pressure = normal_motion(piston, data)
    profile["piston"] = {k: piston["profile"][k] for k in ("gas", "water", "solid")}
    modes = ("hot", "frozen")
    budget = {}
    for mode in modes:
        case = data[mode]
        for key, expected in (("mass", Fraction(8, 15)), ("balance", 0)):
            lo, hi = map(Fraction, case[key])
            if not lo <= expected <= hi:
                raise ValueError(f"Review {mode} {key} enclosure")
        budget[mode] = {
            key: bounds(case[key], 6) for key in ("mass", "balance", "energy")
        }
        budget[mode]["heat"] = {
            name: bounds(pair, 7) for name, pair in case["heat"].items()
        }
    return {
        "profile": profile,
        "curl": front(data),
        "mesh": geometry(data),
        "pressure": pressure,
        "order": surface_order(piston),
        "limits": {
            mode: {
                key: {field: limits(vals) for field, vals in group.items()}
                for key, group in profile[mode].items()
            }
            for mode in (*modes, "hot_minus_frozen", "piston")
        },
        "budget": budget,
        "heat": {
            k: {"value": v, "label": bounds(v, 2, 6)}
            for k, v in data["heat_change"].items()
        },
        "contacts": {
            t: {k: bounds(v, 2, 6) for k, v in group.items()}
            for t, group in data["hot_minus_frozen"].items()
        },
        "balanceChange": bounds(data["balance_change"], 2, 6),
        "energyChange": bounds(data["energy_change"], 2, 6),
    }


def page():
    record = json.dumps(extract(), separators=(",", ":"), allow_nan=False)
    return (
        (ROOT / "thermal_view.html.in")
        .read_text()
        .replace("__RECORDS__", record.replace("<", r"\u003c"))
    )


if __name__ == "__main__":
    print(page(), end="")
