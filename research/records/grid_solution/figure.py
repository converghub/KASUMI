"""Regenerate the vector figure embedded in the integration note (reportlab 4.4.10)."""
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent
CHANNELS = [
    ("shock", "Shock"),
    ("drag", "Interphase drag"),
    ("fluid", "Fluid viscosity"),
    ("solid", "Solid viscosity"),
    ("slip", "Interface slip"),
    ("area", "Area rule"),
    ("time", "Time step"),
    ("iteration", "Iteration stop"),
]


def upper(q):
    with localcontext() as ctx:
        ctx.rounding = ROUND_CEILING
        return format(Decimal(q.numerator) / q.denominator, ".3E").lower()


def draw():
    study = json.loads((ROOT / "comparison.json").read_text())
    archive = gzip.decompress((ROOT / "coupled-grid.txt.gz").read_bytes())
    if hashlib.sha256(archive).hexdigest() != study["archive_sha256"]:
        raise ValueError("wrong comparison for this transcript")
    row = list(map(Fraction, archive.splitlines()[-1].decode().split()))
    if len(row) != 42 or sum(row[:8]) != row[18]:
        raise ValueError("unexpected final ledger")
    c = Canvas(str(ROOT / "ledger.pdf"), pagesize=(460, 203), invariant=1)
    c.setTitle("KASUMI | Heat ledger and independent fixed-grid comparison")
    dark, teal, rust = map(HexColor, ("#182b39", "#00675e", "#a33b14"))
    c.setFillColor(HexColor("#edf5f3"))
    c.rect(0, 181, 460, 22, stroke=0, fill=1)
    c.setFillColor(dark)
    c.setFont("Helvetica-Bold", 9)
    c.drawString(7, 189, "Ledger entry")
    c.drawRightString(187, 189, "Centre")
    c.drawRightString(270, 189, "Width")
    c.drawString(292, 189, "Peak fraction of width used")
    for i, (key, name) in enumerate(CHANNELS):
        y = 166 - 21 * i
        colour = teal if i < 5 else rust
        if i == 5:
            c.setStrokeColor(HexColor("#bacbc9"))
            c.line(0, y + 14, 460, y + 14)
        c.setFillColor(colour)
        c.setFont("Helvetica", 10)
        c.drawString(7, y, name)
        c.setFillColor(dark)
        c.setFont("Courier", 9.2)
        c.drawRightString(187, y, format(float(row[i]), ".5e"))
        c.drawRightString(270, y, upper(row[8+i]))
        ratio = study["max_channel_ratio"][key]
        if not 0 <= ratio <= 1:
            raise ValueError("comparison outside interval")
        c.setFillColor(HexColor("#e8edee"))
        c.rect(292, y, 109, 7, stroke=0, fill=1)
        c.setFillColor(colour)
        c.rect(292, y, 109 * ratio, 7, stroke=0, fill=1)
        c.setFont("Helvetica", 9)
        c.drawRightString(453, y, f"{ratio:.2%}")
    c.setFont("Helvetica", 7.5)
    c.setFillColor(dark)
    c.drawString(7, 3, "Final centres and widths at step 96. Bars use all steps and both tolerance settings.")
    c.save()


if __name__ == "__main__":
    draw()
