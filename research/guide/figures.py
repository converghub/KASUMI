"""Take a figure out of a typeset paper as a small SVG that follows the page's theme.

Lines and areas come from the PDF as they are. Labels become real text, so the
guide can show them in Japanese. Nothing is recomputed here.
"""

import html
import re
import unicodedata

import pymupdf

# Colours of papers/style.typ, and what they are called on the page.
INKS = {
    "#1b2229": "ink", "#00706a": "teal", "#b0401a": "rust", "#5d6871": "grey",
    "#cfd6d8": "rule", "#f3f6f6": "tint", "#f3f6f5": "tint", "#f4f7f7": "tint",
    "#cfebe5": "band", "#ffffff": "paper", "#000000": "ink",
}


def tone(rgb):
    code = "#" + "".join(f"{round(255 * v):02x}" for v in rgb)
    return f"var(--f-{INKS[code]})" if code in INKS else code


def integer(value):
    return (value >> 16 & 255) / 255, (value >> 8 & 255) / 255, (value & 255) / 255


def num(value):
    return f"{value:.2f}".rstrip("0").rstrip(".") or "0"


def lines_of(page):
    for block in page.get_text("dict")["blocks"]:
        for line in block.get("lines", ()):
            if "".join(s["text"] for s in line["spans"]).strip():
                yield line


def place(document, number, top=None):
    """The page and the box of a figure, found from its label in the margin."""
    for page in document:
        lines = list(lines_of(page))
        for line in lines:
            words = "".join(s["text"] for s in line["spans"]).strip()
            if not re.match(rf"Figure\s{number}(\.|$)", words) or "Bold" not in line["spans"][0]["font"]:
                continue
            box = pymupdf.Rect(line["bbox"])
            if box.x0 > 200:  # the caption stands beside the figure
                parts = [g["rect"] for g in page.get_drawings()
                         if g["rect"].x1 < box.x0 and abs(g["rect"].y0 - box.y0) < 150
                         and g["rect"].width < 200]
                area = pymupdf.Rect(parts[0])
                for part in parts:
                    area |= part
                return page, area + (-14, -10, 14, 12)
            foot = box.y0 - 4
            if top:
                return page, pymupdf.Rect(60, top, page.rect.width - 40, foot)
            head = 52.0
            for other in lines:
                size = max(s["size"] for s in other["spans"])
                low = other["bbox"][3]
                # Running text and headings are larger than labels inside a figure.
                if low < foot - 20 and (size > 9.95 or low < 52) and other["bbox"][2] - other["bbox"][0] > 30:
                    head = max(head, low + 3)
            return page, pymupdf.Rect(60, head, page.rect.width - 40, foot)
    raise ValueError(f"no figure {number}")


def shape(drawing, area):
    steps, last = [], None
    for item in drawing["items"]:
        kind, points = item[0], item[1:]
        if kind == "re":
            r = points[0]
            steps.append(f"M{num(r.x0-area.x0)} {num(r.y0-area.y0)}H{num(r.x1-area.x0)}V{num(r.y1-area.y0)}H{num(r.x0-area.x0)}Z")
            last = None
            continue
        if kind == "qu":
            q = points[0]
            points = [q.ul, q.ur, q.lr, q.ll]
            steps.append("M" + "L".join(f"{num(p.x-area.x0)} {num(p.y-area.y0)}" for p in points) + "Z")
            last = None
            continue
        first = points[0]
        if last is None or abs(first.x - last.x) + abs(first.y - last.y) > 0.01:
            steps.append(f"M{num(first.x-area.x0)} {num(first.y-area.y0)}")
        rest = " ".join(f"{num(p.x-area.x0)} {num(p.y-area.y0)}" for p in points[1:])
        steps.append(("L" if kind == "l" else "C") + rest)
        last = points[-1]
    if drawing.get("closePath"):
        steps.append("Z")
    fill, line = drawing.get("fill"), drawing.get("color")
    look = [f'fill="{tone(fill)}"' if fill else 'fill="none"']
    if line and drawing.get("width"):
        look.append(f'stroke="{tone(line)}" stroke-width="{num(drawing["width"])}"')
        dash = re.match(r"\[\s*([\d. ]+?)\s*\]", drawing.get("dashes") or "")
        if dash:
            look.append(f'stroke-dasharray="{dash[1]}"')
    return f'<path {" ".join(look)} d="{"".join(steps)}"/>'


def labels(page, area):
    for line in lines_of(page):
        box = pymupdf.Rect(line["bbox"])
        if area.contains(pymupdf.Point((box.x0 + box.x1) / 2, (box.y0 + box.y1) / 2)):
            yield box, line


def plain(text):
    return re.sub(r"\s+", " ", unicodedata.normalize("NFKC", text)).strip()


def around(boxes):
    whole = pymupdf.Rect(boxes[0])
    for box in boxes[1:]:
        whole |= box
    return whole


def look(span, japanese=False):
    out = f'style="font-size:calc({num(span["size"])}px*var(--fs,1))" fill="{tone(integer(span["color"]))}"'
    if "Bold" in span["font"]:
        out += ' font-weight="600"'
    # Variables lean, numbers and words do not.
    if not japanese and "Math" in span["font"] and re.search("[A-Za-zα-ω]", plain(span["text"])):
        out += ' class="m"'
    return out


def write(spans, area, japanese=None):
    """One line of a label. Raised and lowered parts keep their height."""
    if japanese:
        spans = spans[:1]
    out, last = "", None
    for span in spans:
        x, y = span["origin"]
        text = html.escape(japanese or plain(span["text"]))
        shift = "" if last is None else f' dy="{num(y-last["origin"][1])}"'
        if last is None or not -0.6 < x - last["bbox"][2] < 3:
            shift = f' x="{num(x-area.x0)}" y="{num(y-area.y0)}"'
        elif x - last["bbox"][2] > 1.2:
            text = " " + text
        style = look(span, bool(japanese))
        if 'class="m"' in style:
            text = re.sub(r"\s*(=)\s*", r" \1 ", text)
            text = re.sub(r"([\d.=−]+)", r'<tspan class="n">\1</tspan>', text)
        out += f"<tspan{shift} {style}>{text}</tspan>"
        last = span
    return f"<text>{out}</text>"


def draw(document, figure):
    """Return the lines and labels of one figure with the boxes that hold them."""
    page, area = place(document, figure["number"], figure.get("top"))
    words = dict(figure.get("words", {}))
    drawn = [(pymupdf.Rect(d["rect"]), d) for d in page.get_drawings()]
    drawn = [(r, d) for r, d in drawn if r.x0 >= area.x0 - 2 and r.x1 <= area.x1 + 2
             and r.y0 >= area.y0 - 2 and r.y1 <= area.y1 + 2]
    if not drawn:
        raise ValueError("the figure is empty")
    # Axes and grid lines tell where the plot ends. Bars of fractions do not.
    side = figure.get("side", False)
    edge = max(r.x1 for r, _ in drawn if side or r.width > 40 or r.height > 20)
    drawn = [(r, d) for r, d in drawn if r.x0 <= edge + 3]
    kept, covered = [], []
    for box, line in labels(page, area):
        text = plain("".join(s["text"] for s in line["spans"]))
        # The papers explain a figure beside it. The guide does so below it.
        if not side and box.x0 > edge + 3:
            continue
        if text in words:
            covered.append(box)
            text = words.pop(text)
            if text:
                kept.append((box, line, text))
        else:
            kept.append((box, line, None))
    if words:
        raise ValueError(f"labels not found: {list(words)}")
    # A fraction written out in words leaves its bar behind.
    drawn = [(r, d) for r, d in drawn if not (r.height < 0.01 and r.width < 22
             and any((c + (-1, 0, 12, 1)).contains(r.tl) for c in covered))]
    inner = around([r + (-1.5, -1.5, 1.5, 1.5) for r, _ in drawn])
    # The page sets labels in its own typeface, which runs wider.
    room = [pymupdf.Rect(b.x0, b.y0, b.x0 + max(b.width * 1.12, len(t or "") * l["spans"][0]["size"]), b.y1)
            for b, l, t in kept]
    outer = around([inner] + room) + (-2, -2, 2, 2)
    text = [write([s for s in line["spans"] if s["text"].strip()], outer, japanese)
            for _, line, japanese in kept]
    size = lambda box: [round(box.width, 1), round(box.height, 1)]
    return {
        "lines": "".join(shape(d, outer) for _, d in drawn),
        "labels": "".join(text),
        "whole": [0, 0, *size(outer)],
        "plot": [round(inner.x0 - outer.x0, 1), round(inner.y0 - outer.y0, 1), *size(inner)],
    }
