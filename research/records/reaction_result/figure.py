"""Vector plots from the archived VTK samples and 36 recorded steps."""

import json
import math
import struct
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

root = Path(__file__).resolve().parent
track = json.loads((root / "history.json").read_text())
doc = json.loads((root / "summary.json").read_text())
n = doc["parameters"]["grid"]
cells = 2 * n**3
raw = (root / "fields.vtk").read_bytes()
ink = "#173445"
teal = "#00665E"
rust = "#AB461C"
grey = "#46646B"
mint = "#E1F4ED"
cream = "#F7F9F6"
ocean = "#B6DFEB"
copper = "#E9AF7A"


def field(name):
    marker = f"SCALARS {name} double 1\nLOOKUP_TABLE default\n".encode()
    return struct.unpack_from(f">{cells}d", raw, raw.index(marker) + len(marker))


def draw(name, height):
    c = Canvas(str(root / name), pagesize=(470, height), invariant=1, pageCompression=1)
    c.setTitle("Elastic response in the reference tank")
    return c


def label(c, x, y, text, size=9, color=ink, bold=False):
    c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
    c.setFillColor(HexColor(color))
    c.drawString(x, y, text)


def line(c, points, col, width=0.7):
    path = c.beginPath()
    path.moveTo(*points[0])
    for p in points[1:]:
        path.lineTo(*p)
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(width)
    c.drawPath(path, stroke=1, fill=0)


def box(c, x, y, w, h, col):
    c.setFillColor(HexColor(col))
    c.rect(x, y, w, h, stroke=0, fill=1)


def index(i, j, k):
    return i + 2 * n * (j + n * k)


def plot(c, x, y, w, h, values, hi, color):
    for t in (0, 0.5, 1, 1.5):
        X = x + w * t / 1.5
        line(c, [(X, y), (X, y + h)], "#CCDAD8", 0.5)
        label(c, X - 3, y - 10, f"{t:g}", 7.5, grey)
    line(c, [(x, y + h), (x, y), (x + w, y)], grey, 0.5)
    coords = [
        (x + w * a["t"] / 1.5, y + h * b / hi)
        for a, b in zip(track, values, strict=True)
    ]
    line(c, coords, color, 1.4)
    c.setFillColor(HexColor(color))
    c.circle(*coords[-1], 1.8, stroke=0, fill=1)


def section():
    c = draw("section.pdf", 206)
    m, eta = field("material"), field("surface")
    marker = b"VECTORS velocity double\n"
    v = list(
        struct.iter_unpack(">ddd", raw[raw.index(marker) + len(marker) :][: 24 * cells])
    )
    label(c, 4, 190, "A    Vertical section at z = 13/24", 10, teal, True)
    label(c, 4, 175, "Gas", 8, grey)
    label(c, 49, 175, "Water", 8, grey)
    label(c, 105, 175, "Solid", 8, grey)
    for x, col in [(23, cream), (75, ocean), (127, copper)]:
        box(c, x, 174, 15, 8, col)
    label(c, 163, 175, "Velocity", 8, grey)
    line(c, [(198, 178), (217, 178), (214, 180)], ink)
    label(c, 234, 175, "Inlet", 8, rust)
    line(c, [(257, 178), (275, 178)], rust, 2)
    pitch = 12
    for j in range(n):
        for i in range(2 * n):
            loc = index(i, j, n // 2)
            x, y = 5 + i * pitch, 19 + j * pitch
            box(
                c,
                x,
                y,
                pitch - 0.18,
                pitch - 0.18,
                [None, cream, ocean, copper][int(m[loc])],
            )
            u, w, _ = v[loc]
            sz = math.hypot(u, w)
            if sz:
                dx, dy = u / sz, w / sz
                a = 5.3 * math.sqrt(sz / 0.08)
                X, Y = x + 6 + dx * a, y + 6 + dy * a
                line(c, [(x + 6 - dx * a, y + 6 - dy * a), (X, Y)], ink, 0.62)
                t = min(a, 1.8)
                line(
                    c,
                    [
                        (X - t * dx - t * 0.6 * dy, Y - t * dy + t * 0.6 * dx),
                        (X, Y),
                        (X - t * dx + t * 0.6 * dy, Y - t * dy - t * 0.6 * dx),
                    ],
                    ink,
                    0.65,
                )
    for i in range(2 * n):
        idx = index(i, n // 2 - 1, n // 2)
        if m[idx] == 2 and m[idx + 2 * n] == 1:
            yy = 91 + 5 * 144 * eta[idx]
            line(c, [(5 + i * pitch, yy), (5 + (i + 1) * pitch, yy)], teal, 2.0)
    line(c, [(5, 19), (293, 19), (293, 163), (5, 163), (5, 19)], grey)
    line(c, [(293, 91), (293, 163)], rust, 2.7)
    label(c, 5, 4, "Waterline displacement magnified 5 times", 8, teal, True)
    label(c, 313, 190, "B    Maximum over faces", 10, teal, True)
    for key, desc, y, col, hi in (
        ("jump", "Pressure jump", 115, rust, 0.08),
        ("surface", "Water displacement", 24, teal, 0.025),
    ):
        values = [a[key] for a in track]
        label(c, 314, y + 52, desc, 8.5, ink, True)
        label(c, 425, y + 52, f"{max(values):.5f}", 8.5, col, True)
        plot(c, 320, y, 138, 45, values, hi, col)
    label(c, 355, 1, "Time", 8, grey)
    c.showPage()
    c.save()


def shade(x):
    # Zero stays white. Positive amounts use a common four-decade scale
    # relative to the peak of the corresponding panel.
    if x <= 0:
        return "#F6F7F4"
    colors = ["D5E5E2", "72C7B1", "138778", "13425B", "0B223B"]
    t = max(0, min(4, 4 + math.log10(x)))
    i = min(3, int(t))

    def component(k):
        a, b = [int(s[k : k + 2], 16) for s in colors[i : i + 2]]
        return f"{round(a + (b - a) * (t - i)):02x}"

    return "#" + "".join(component(k) for k in (0, 2, 4))


def thermal():
    c = draw("heats.pdf", 220)
    for k, (key, title) in enumerate(
        [
            ("shock", "Shock"),
            ("drag", "Gas-water drag"),
            ("fluid", "Fluid viscosity"),
            ("solid", "Solid viscosity"),
            ("slip", "Solid slip"),
        ]
    ):
        f = field("heat_" + key)
        x, y = 3 + 157 * (k % 3), 127 - 99 * (k // 3)
        label(c, x, y + 78, title, 9.5, teal, True)
        q = [
            sum(f[index(i, j, z)] for z in range(n)) / n
            for j in range(n)
            for i in range(2 * n)
        ]
        peak = max(q)
        assert math.isclose(
            sum(q) / n**2, doc["primary"]["heating"][key], rel_tol=1e-12
        )
        for j in range(n):
            for i in range(2 * n):
                box(c, x + 6 * i, y + 6 * j, 5.94, 5.94, shade(q[i + 2 * n * j] / peak))
        label(c, x, y - 10, f"Peak    {peak:.3e}", 8, grey)
    label(c, 317, 106, "Midpoint bound (0 to 5e-10)", 9, rust, True)
    plot(c, 324, 28, 135, 66, [r["radius"] * 1e10 for r in track], 5, rust)
    label(c, 4, 1, "Relative level", 8, grey)
    for i, b in enumerate(["0", "0.0001", "0.001", "0.01", "0.1", "1"]):
        x = 61 + i * 42
        box(c, x, 1, 11, 7, shade(float(b)))
        label(c, x + 13, 1, b, 8, ink)
    label(c, 352, 1, "Step end time", 8, grey)
    c.showPage()
    c.save()


if __name__ == "__main__":
    section()
    thermal()
