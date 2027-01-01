"""Draw the central cross-section from Benchmark.bent_interface, using the same scale."""
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ink = HexColor("#142b38")
sea = HexColor("#b2e2db")
foam = HexColor("#e3f2f6")
teal = HexColor("#00675e")
rust = HexColor("#ac4c23")
paper = HexColor("#f7fafa")
canvas = Canvas(str(Path(__file__).with_name("section.pdf")),
                pagesize=(470, 223), invariant=1, pageCompression=1)
canvas.setTitle("Material section and the interpolation witness")


def label(x, y, text, size=9, color=ink, bold=False):
    canvas.setFillColor(color)
    canvas.setFont("Helvetica-Bold" if bold else "Helvetica", size)
    canvas.drawString(x, y, text)


def curve(points, color, width=0.8, fill=None):
    path = canvas.beginPath()
    path.moveTo(*points[0])
    for p in points[1:]:
        path.lineTo(*p)
    canvas.setLineWidth(width)
    canvas.setStrokeColor(color)
    if fill:
        path.close()
        canvas.setFillColor(fill)
    canvas.drawPath(path, stroke=1, fill=int(fill is not None))


canvas.setFillColor(paper)
canvas.rect(0, 0, 470, 223, stroke=0, fill=1)
ys = [i/80 for i in range(-80, 81)]
scale = 44
for center, time, title in [(104, 0, "A    Initial labels"), (333, .5, "B    Final placement")]:
    lam = 1 + time

    def line(x):
        return [(center + scale * lam * y, 98 + scale * (lam*x + time*max(y, 0)**2))
                for y in ys]

    label(center - 77, 201, title, size=11, bold=True)
    label(center + 48, 201, "t = 0" if not time else "t = 1/2", color=teal, bold=True)
    curve(line(1) + line(0)[::-1], ink, fill=foam)
    curve(line(0) + line(-1)[::-1], ink, fill=sea)
    for i in [-.75, -.5, -.25, .25, .5, .75]:
        curve(line(i), HexColor("#ffffff"), .44)
    for k in range(20, 160, 20):
        curve([line(1)[k], line(-1)[k]], HexColor("#ffffff"), .44)
    curve(line(0), teal, 1.95)
    canvas.setStrokeColor(ink)
    canvas.setFillColor(HexColor("#df814d"))
    canvas.setLineWidth(.9)
    r = scale * lam
    canvas.circle(center - r/2, 98 - r/2, r/4, stroke=1, fill=1)
    label(center - r/2 - 3, 95 - r/2, "S", bold=True)
    label(center - r*.63, 95 + r*.55, "Gas", bold=True)
    label(center + 6, 95 - r*.53, "Water", bold=True)
    px, py = center + r/16, 98 + scale*time/256
    canvas.setFillColor(rust)
    canvas.setStrokeColor(HexColor("#ffffff"))
    canvas.circle(px, py, 3, stroke=1, fill=1)
    curve([(px+1, py+3), (px+12, py+17), (px+29, py+17)], rust, .8)
    label(px+14, py+21, "P", 9, rust, True)
    label(center - 71, 11, "Volume factor   1" if not time else "Volume factor   27/8", 9, teal, True)
curve([(215, 15), (215, 206)], HexColor("#becfd0"), .55)
canvas.save()
