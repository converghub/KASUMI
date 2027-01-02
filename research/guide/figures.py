"""Take a figure out of a typeset paper and set it for the screen.

Curves, areas and points come from the PDF. The plot is stretched to the shape of
the page, one for a desk and one for a phone, while points stay round and words
keep one readable size. Words stand beside the thing they name. No value changes.
"""

import html
import re
import unicodedata

import pymupdf

# Colours of papers/_guide_style.typ, and what they are called on the page.
INKS = {
    "#1b2229": "ink", "#00706a": "teal", "#b0401a": "rust", "#5d6871": "grey",
    "#cfd6d8": "rule", "#f3f6f6": "tint", "#f3f6f5": "tint", "#f4f7f7": "tint",
    "#cfebe5": "band", "#ffffff": "paper", "#000000": "ink",
}
# Width of the drawing and height of the plot in units, then the size of numbers
# and of words. A desk shows a unit as about 1.8 pixels, a phone as about 1.5.
SHAPES = {"desk": (500, 158, 8.4, 9.2), "phone": (232, 146, 8.6, 9.2)}
GAP = 5


def tone(rgb):
    code = "#" + "".join(f"{round(255 * v):02x}" for v in rgb)
    return f"var(--f-{INKS[code]})" if code in INKS else code


def integer(value):
    return (value >> 16 & 255) / 255, (value >> 8 & 255) / 255, (value & 255) / 255


def num(value):
    return f"{value:.2f}".rstrip("0").rstrip(".") or "0"


def plain(text):
    return re.sub(r"\s+", " ", unicodedata.normalize("NFKC", text)).strip()


def span_of(text, size):
    """Width of a label. Japanese letters are square, the rest is about half."""
    return size * sum(1.0 if ord(c) > 0x2E80 else 0.3 if c in " .,'" else 0.6 for c in text)


def around(boxes):
    """The box of several boxes. The library's union would skip a level line."""
    boxes = list(boxes)
    return pymupdf.Rect(min(b.x0 for b in boxes), min(b.y0 for b in boxes),
                        max(b.x1 for b in boxes), max(b.y1 for b in boxes))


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
                return page, around(parts) + (-14, -10, 14, 12)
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


class Plot:
    """The marks and words of one figure as the paper has them."""

    def __init__(self, document, figure):
        page, area = place(document, figure["number"], figure.get("top"))
        words = dict(figure.get("words", {}))
        marks = [(pymupdf.Rect(d["rect"]), d) for d in page.get_drawings()]
        marks = [(r, d) for r, d in marks if r.x0 >= area.x0 - 2 and r.x1 <= area.x1 + 2
                 and r.y0 >= area.y0 - 2 and r.y1 <= area.y1 + 2]
        if not marks:
            raise ValueError("the figure is empty")
        # Axes and grid lines tell where the plot ends. Bars of fractions do not.
        side = figure.get("side", False)
        edge = max(r.x1 for r, _ in marks if side or r.width > 40 or r.height > 20)
        marks = [(r, d) for r, d in marks if r.x0 <= edge + 3]
        self.words, covered, seen = [], [], {}
        for line in lines_of(page):
            box = pymupdf.Rect(line["bbox"])
            if not area.contains(pymupdf.Point((box.x0 + box.x1) / 2, (box.y0 + box.y1) / 2)):
                continue
            # The papers explain a figure beside it. The guide does so on it.
            if not side and box.x0 > edge + 3:
                continue
            text = plain("".join(s["text"] for s in line["spans"]))
            seen[text] = seen.get(text, 0) + 1
            if f"{text}#{seen[text]}" in words:
                words[text] = words.pop(f"{text}#{seen[text]}")
            if text in words:
                covered.append(box)
                text = words.pop(text)
                if text:
                    span = line["spans"][0]
                    self.words.append((box, [(text, span, 0.0)], True))
                continue
            for part in self.pieces(line["spans"]):
                self.words.append((around([pymupdf.Rect(s["bbox"]) for _, s, _ in part]), part, False))
        # A fraction written out in words leaves its bar behind.
        self.marks = [(r, d) for r, d in marks if not (r.height < 0.01 and r.width < 22
                      and any((c + (-1, 0, 12, 1)).contains(r.tl) for c in covered))]
        self.fractions(words)
        if words:
            raise ValueError(f"labels not found: {list(words)}")
        if not figure.get("labels", True):  # the guide names everything itself
            self.words = []
        self.box = around([r for r, _ in self.marks])

    def fractions(self, words):
        """Write a/b on one line in place of a small stacked fraction."""
        for bar in [m for m in self.marks if m[0].height < 0.01 and m[0].width < 22]:
            middle, level = (bar[0].x0 + bar[0].x1) / 2, bar[0].y0
            near = [w for w in self.words if abs((w[0].x0 + w[0].x1) / 2 - middle) < 5
                    and abs((w[0].y0 + w[0].y1) / 2 - level) < 11]
            if len(near) != 2:
                continue
            high, low = sorted(near, key=lambda w: w[0].y0)
            text, span, _ = high[1][0]
            size = max(8.2, span["size"])
            span = {**span, "size": size, "origin": (span["origin"][0], level + 0.36 * size)}
            whole = around([high[0], low[0]])
            self.words = [w for w in self.words if w is not high and w is not low]
            text = f"{text}/{low[1][0][0]}"
            japanese = words.pop(text, None)
            self.words.append((whole, [(japanese or text, span, 0.0)], japanese is not None))
            self.marks.remove(bar)

    @staticmethod
    def pieces(spans):
        """Split a line where the paper jumps, as between the parts of a fraction."""
        out, last = [], None
        for span in spans:
            if not span["text"].strip():
                continue
            text, step = plain(span["text"]), 0.0
            if last is None or not -0.6 < span["origin"][0] - last["bbox"][2] < 3:
                out.append([])
            else:
                step = span["origin"][1] - last["origin"][1]
                if span["origin"][0] - last["bbox"][2] > 1.2:
                    text = " " + text
            out[-1].append((text, span, step))
            last = span
        return out


def draw(plot, figure, kind):
    """One figure for a desk or for a phone, as an svg element."""
    width, height, small, large = SHAPES[kind]
    height = figure.get("height", {}).get(kind, height)
    box = plot.box
    left, right = [0.0], [0.0]
    for b, part, japanese in plot.words:
        long = sum(span_of(t, large if japanese else small) for t, _, _ in part)
        if (b.x0 + b.x1) / 2 < box.x0:
            left.append(long + GAP)
        elif (b.x0 + b.x1) / 2 > box.x1:
            right.append(long + GAP)
    room = width - max(left) - max(right) - 2
    if figure.get("round"):  # a shape in space keeps its proportions
        across = min(room, height * box.width / box.height)
        height = across * box.height / box.width
    else:
        across = room
    kx, ky = across / box.width, height / box.height
    x0 = max(left) + (room - across) / 2 + 1

    def px(x):
        if x < box.x0:
            return x0 + x - box.x0
        return x0 + (across + x - box.x1 if x > box.x1 else (x - box.x0) * kx)

    def py(y):
        if y < box.y0:
            return y - box.y0
        return height + y - box.y1 if y > box.y1 else (y - box.y0) * ky

    ink, text, ends = [], [], [0.0, height]
    look, path, tail = None, "", None
    for rect, mark in plot.marks:
        style, steps, head, end = shape(mark, rect, px, py, figure.get("round", False))
        # A curve comes as many short strokes. Joined, it has no seams.
        if head and tail and style == look and abs(head[0] - tail[0]) + abs(head[1] - tail[1]) < 1:
            path += re.sub(r"^M[-\d.]+ [-\d.]+", "", steps)
        else:
            if path:
                ink.append(f'<path {look} d="{path}"/>')
            look, path = style, steps
        tail = end
    ink.append(f'<path {look} d="{path}"/>')
    for b, part, japanese in plot.words:
        out, look = chunk(b, part, japanese, box, px, py, small, large, (x0, across))
        ends += look
        text.append(out)
    for note in figure.get("notes", ()):
        spot = note.get(kind, note.get("at"))
        if not spot:
            continue
        x, y = x0 + spot[0] * across, spot[1] * height
        rows = (note.get("short", note["say"]) if kind == "phone" else note["say"]).split("\n")
        anchor = note.get(f"{kind}_anchor", note.get("anchor", "middle"))
        high, low = y - 0.86 * large, y + (len(rows) - 1) * large * 1.4 + 0.2 * large
        wide = max(span_of(row, large) for row in rows)
        near = x - {"start": 0, "middle": wide / 2, "end": wide}[anchor]
        aims = note.get(f"{kind}_to", note.get("to", []))
        for tx, ty in [aims] if aims and not isinstance(aims[0], list) else aims:
            ink.append(lead((near - 3, high - 2, near + wide + 3, low + 2), x0 + tx * across, ty * height))
        for i, row in enumerate(rows):
            text.append(f'<text x="{num(x)}" y="{num(y + i * large * 1.4)}" text-anchor="{anchor}" font-size="{large}" '
                        f'font-weight="600" fill="var(--t-{note.get("ink", "ink")})">{html.escape(row)}</text>')
        ends += [high, low]
    if "x" in figure:
        y = max(ends) + large + 4
        text.append(f'<text x="{num(x0 + across)}" y="{num(y)}" text-anchor="end" font-size="{large}" fill="var(--t-grey)">{html.escape(figure["x"])} →</text>')
        ends.append(y + 3)
    edge = 1 if kind == "phone" or figure.get("round") else x0 - max(left) + 1
    if "y" in figure:
        y = min(ends) - 8
        text.append(f'<text x="{num(edge)}" y="{num(y)}" font-size="{large}" fill="var(--t-grey)">{html.escape(figure["y"])}</text>')
        ends.append(y - large)
    if "key" in figure:
        signs, foot = legend(figure["key"], kind, width, large, edge, min(ends) - 9)
        text.append(signs)
        ends.append(foot)
    top, foot = min(ends) - 2, max(ends) + 2
    return (f'<svg class="{kind}" viewBox="0 {num(top)} {width} {num(foot - top)}" style="--ratio:{width / (foot - top):.3f}" '
            f'aria-hidden="true"><g class="ink">{"".join(ink)}</g><g class="say">{"".join(text)}</g></svg>')


def lead(box, tx, ty):
    """A fine line from the nearest side of a label to the thing it names."""
    sx, sy = min(max(tx, box[0]), box[2]), min(max(ty, box[1]), box[3])
    if box[0] < tx < box[2]:
        sx = tx
    far = ((tx - sx) ** 2 + (ty - sy) ** 2) ** 0.5
    if far < 6:
        return ""
    cut = (far - 4.5) / far
    return (f'<path class="lead" fill="none" stroke="var(--f-grey)" stroke-width=".7" '
            f'd="M{num(sx)} {num(sy)}L{num(sx + (tx - sx) * cut)} {num(sy + (ty - sy) * cut)}"/>')


def legend(entries, kind, width, large, edge, floor):
    """What the marks mean, in rows above the plot."""
    rows, x = [[]], edge
    for entry in entries:
        said = entry.get("short", entry["say"]) if kind == "phone" else entry["say"]
        wide = 15 + span_of(said, large)
        if rows[-1] and x + wide > width:
            rows.append([])
            x = edge
        rows[-1].append((x, entry, said))
        x += wide + 13
    out, y = "", floor - (len(rows) - 1) * large * 1.55
    top = y - large
    for row in rows:
        for x, entry, said in row:
            c, my = f'var(--f-{entry.get("ink", "ink")})', num(y - 0.36 * large)
            sign = {
                "line": f'<path d="M{num(x)} {my}h11" stroke="{c}" stroke-width="2.2" stroke-linecap="round"/>',
                "dash": f'<path d="M{num(x)} {my}h11" stroke="{c}" stroke-width="1.4" stroke-dasharray="3 2"/>',
                "dot": f'<circle cx="{num(x + 6)}" cy="{my}" r="2.9" fill="{c}"/>',
                "ring": f'<circle cx="{num(x + 6)}" cy="{my}" r="2.6" fill="none" stroke="{c}" stroke-width="1.3"/>',
                "box": f'<rect x="{num(x + 2)}" y="{num(y - 0.36 * large - 4)}" width="8" height="8" rx="1.4" fill="{c}"/>',
            }[entry.get("mark", "line")]
            out += (f'{sign}<text x="{num(x + 15)}" y="{num(y)}" font-size="{large}" font-weight="600" '
                    f'fill="var(--t-ink)">{html.escape(said)}</text>')
        y += large * 1.55
    return out, top


def shape(mark, rect, px, py, plane):
    kinds = {item[0] for item in mark["items"]}
    # Points move as they are.
    point = not plane and max(rect.width, rect.height) < 12 and min(rect.width, rect.height) > 1.5 and kinds & {"c", "re", "qu"}
    if point:
        cx, cy = (rect.x0 + rect.x1) / 2, (rect.y0 + rect.y1) / 2
        mx, my = px(cx) - cx, py(cy) - cy
        fx, fy = (lambda x: x + mx), (lambda y: y + my)
    else:
        fx, fy = px, py
    dot = lambda p: f"{num(fx(p.x))} {num(fy(p.y))}"
    steps, last, starts = [], None, []
    for item in mark["items"]:
        kind, points = item[0], item[1:]
        if kind == "re":
            r = points[0]
            steps.append(f"M{num(fx(r.x0))} {num(fy(r.y0))}H{num(fx(r.x1))}V{num(fy(r.y1))}H{num(fx(r.x0))}Z")
            last = None
            continue
        if kind == "qu":
            q = points[0]
            steps.append("M" + "L".join(dot(p) for p in (q.ul, q.ur, q.lr, q.ll)) + "Z")
            last = None
            continue
        first = points[0]
        if last is None or abs(first.x - last.x) + abs(first.y - last.y) > 0.01:
            steps.append("M" + dot(first))
            starts.append((fx(first.x), fy(first.y)))
        steps.append(("L" if kind == "l" else "C") + " ".join(dot(p) for p in points[1:]))
        last = points[-1]
    if mark.get("closePath"):
        steps.append("Z")
    fill, line = mark.get("fill"), mark.get("color")
    look = [f'fill="{tone(fill)}"' if fill else 'fill="none"']
    if line and mark.get("width"):
        look.append(f'stroke="{tone(line)}" stroke-width="{num(mark["width"])}"')
        dash = re.match(r"\[\s*([\d. ]+?)\s*\]", mark.get("dashes") or "")
        if dash:
            look.append(f'stroke-dasharray="{dash[1]}"')
    elif kinds == {"re"}:
        look.append('shape-rendering="crispEdges"')  # cells of a grid touch
    # Where an open stroke begins and ends, so that the next one can go on.
    single = len(starts) == 1 and not fill and not mark.get("closePath") and "stroke-dasharray" not in look[-1]
    return " ".join(look), "".join(steps), single and starts[0], single and (fx(last.x), fy(last.y))


def chunk(b, part, japanese, box, px, py, small, large, across):
    """A label of the paper, held at the side where it touches the plot."""
    middle, y = (b.x0 + b.x1) / 2, part[0][1]["origin"][1]
    x0, wide = across
    if middle < box.x0:
        anchor, x = "end", x0 - GAP
    elif middle > box.x1:
        anchor, x = "start", x0 + wide + GAP
    elif b.x0 - box.x0 < 14 and (japanese or b.width > 24) and b.y0 < box.y1:
        anchor, x = "start", x0 + b.x0 - box.x0
    else:
        anchor, x = "middle", px(middle)
    if box.y0 <= y <= box.y1 + 1:  # keep the distance to the line it names
        centre = y - 2.6
        y = py(centre) + 2.6
    else:
        y = py(y)
    out = ""
    for i, (words, span, step) in enumerate(part):
        size = small * min(1, span["size"] / 7.4)
        colour = tone(integer(span["color"])).replace("--f-", "--t-")
        if not japanese and anchor != "start" and re.fullmatch(r"[\d.+−/ ]+", words):
            colour = "var(--t-grey)"
        look = f'font-size="{num(large if japanese else size)}" fill="{colour}"'
        words = html.escape(words)
        if "Bold" in span["font"]:
            look += ' font-weight="600"'
        # Variables lean, numbers and words do not.
        if not japanese and "Math" in span["font"] and re.search("[A-Za-zα-ω]", words):
            look += ' class="m"'
            words = re.sub(r"\s*(=)\s*", r" \1 ", words)
            words = re.sub(r"([\d.=−]+)", r'<tspan class="n">\1</tspan>', words)
        shift = f' dy="{num(step)}"' if i else ""
        out += f"<tspan{shift} {look}>{words}</tspan>"
    return (f'<text x="{num(x)}" y="{num(y)}" text-anchor="{anchor}">{out}</text>',
            [y - (large if japanese else small), y + 3])
