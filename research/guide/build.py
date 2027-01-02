"""Build the Japanese guide to the papers. Run from the research directory:

    uv run --no-project --python 3.12 --with pymupdf --with markdown-it-py \
        --with latex2mathml --with budoux python guide/build.py

Input is guide/papers.toml, the typeset PDFs and records/*/README.md. Output is
output/guide, which opens from disk without a server or a network connection.
With --check nothing is written; the command fails if output/guide is out of date.
"""

import html
import json
import os
import re
import sys
import tomllib
import unicodedata
import urllib.parse
from pathlib import Path

import budoux
import pymupdf
from latex2mathml.converter import convert
from markdown_it import MarkdownIt

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).parent))
import figures  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "guide"
OUT = ROOT / "output/guide"
esc = html.escape

ICONS = {
    "back": '<path d="M14.5 5.5 8 12l6.5 6.5"/>',
    "down": '<path d="m6 9.5 6 6 6-6"/>',
    "next": '<path d="M9.5 5.5 16 12l-6.5 6.5"/>',
    "search": '<circle cx="11" cy="11" r="6"/><path d="m15.5 15.5 4 4"/>',
    "half": '<circle cx="12" cy="12" r="7.5"/><path d="M12 4.5a7.5 7.5 0 0 1 0 15z" fill="currentColor"/>',
    "pdf": '<path d="M7 3.5h7l4 4v13H7zM14 3.5v4h4M10 12.5h5M10 16h5"/>',
    "read": '<path d="M12 6.5c-2-1.4-4.500-1.800-7.500-1.500v13c3-.3 5.500.1 7.500 1.500 2-1.400 4.500-1.800 7.500-1.500V5c-3-.3-5.500.1-7.500 1.500zM12 6.500v13"/>',
    "play": '<path d="M8 5.500v13l10.500-6.500z"/>',
    "check": '<path d="m5 12.500 4.500 4.500L19 7.500"/>',
}
MARK = (
    '<svg width="27" height="23" viewBox="0 0 40 34" fill="none" aria-hidden="true"><path d="M2 11H10C19 11 18 3 28 3H37'
    "M2 17H9C20 17 18 9 28 9H37M2 23H10C19 23 18 31 28 31H37M16 17H22\" stroke=\"currentColor\" stroke-width=\"2.7\" "
    'stroke-linecap="round"/><circle cx="29" cy="18" r="4.7" fill="currentColor"/></svg>'
)


ICON = "data:image/svg+xml," + urllib.parse.quote(
    MARK.replace("<svg ", '<svg xmlns="http://www.w3.org/2000/svg" ').replace("currentColor", "#1a9e90")
)


def icon(name):
    return (
        '<svg class="icon" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" '
        f'stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">{ICONS[name]}</svg>'
    )


PHRASES = budoux.load_default_japanese_parser()


def phrased(text):
    """Allow a line to end only between phrases. WebKit cannot find them itself."""
    return "<wbr>".join(esc(part) for part in PHRASES.parse(text))


def linked(text, papers):
    """Phrased text in which {name} becomes a link to that paper."""
    parts = re.split(r"\{([a-z-]+)\}", text)
    return "".join(f'<a href="#{p}">{phrased(papers[p]["title"])}</a>' if i % 2 else phrased(p)
                   for i, p in enumerate(parts))


# ---------------------------------------------------------------- index
def plate(paper, drawn):
    """The figure in both shapes. The page shows the one that fits."""
    return f"""<figure>{drawn['desk']}{drawn['phone']}
<figcaption>{phrased(paper['figure']['read'])}</figcaption></figure>"""


def article(paper, drawn, theme, facts, papers, after):
    name = paper["id"]
    points = "".join(f"<li>{phrased(p)}</li>" for p in paper["points"])
    demo = f'<a class="ghost" href="../../{paper["demo"]}">{icon("play")}動かして見る</a>' if "demo" in paper else ""
    pdf = f'<a class="ghost" href="../pdf/{name}.pdf">{icon("pdf")}英語の論文</a>'
    return f"""<article id="{name}" class="paper" data-theme-id="{theme['id']}" hidden aria-labelledby="t-{name}">
<header><a class="back" href="#">{icon('back')}一覧</a><p class="tag">{esc(theme['name'])}</p><div class="links">{demo}{pdf}<a class="primary" href="{name}.html">{icon('read')}くわしい解説</a></div></header>
<h2 id="t-{name}" tabindex="-1">{phrased(paper['title'])}</h2>
<dl class="qa"><dt>問い</dt><dd>{phrased(paper['question'])}</dd><dt>答え</dt><dd class="answer">{phrased(paper['answer'])}</dd></dl>
{plate(paper, drawn)}
<div class="more"><section><h3>要点</h3><ul>{points}</ul></section>
<section><h3>あてはまる範囲</h3><p>{linked(paper['limit'], papers)}</p></section></div>
<nav class="onward"><a class="primary" href="{name}.html">{icon('read')}くわしい解説を読む</a><a class="next" href="#{after['id']}"><small>次の論文</small><b>{phrased(after['title'])}</b>{icon('next')}</a></nav>
<p class="origin">論文 {paper['no']:02}<cite lang="en">{esc(facts['title'])}</cite>PDF {facts['pages']}ページ。査読前の研究原稿です。導出・証明・執筆に AI を使っています。世界初かどうかは確定していません。</p>
</article>"""


def shell(title, body, kind, head=""):
    return f"""<!doctype html>
<html lang="ja">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="color-scheme" content="dark light">
<title>{esc(title)}</title>
<link rel="icon" href="{ICON}">
<link rel="stylesheet" href="guide.css">
<script src="guide.js"></script>{head}
</head>
<body class="{kind}">
{body}
</body>
</html>
"""


def index(data, facts, drawn):
    themes = {t["id"]: t for t in data["themes"]}
    papers = sorted(data["papers"], key=lambda p: list(themes).index(p["theme"]))
    known = {p["id"]: p for p in papers}
    rows = "".join(
        f'<section><h2>{esc(t["name"])}</h2>'
        + "".join(f'<a href="#{p["id"]}" data-id="{p["id"]}">{phrased(p["title"])}</a>' for p in papers if p["theme"] == t["id"])
        + "</section>"
        for t in themes.values()
    )
    articles = "\n".join(
        article(p, drawn[p["id"]], themes[p["theme"]], facts[p["id"]], known, papers[(i + 1) % len(papers)])
        for i, p in enumerate(papers))
    body = f"""<nav id="list" aria-label="論文の一覧">
<header><a class="brand" href="#" aria-label="論文の一覧へ">{MARK}<h1>KASUMI の論文</h1></a>
<label class="find">{icon('search')}<input id="find" type="search" placeholder="探す" aria-label="言葉で論文を探す" autocomplete="off" spellcheck="false"></label>
<button type="button" class="ghost round" id="tone" aria-label="明るさを切り替える">{icon('half')}</button></header>
<div id="rows">{rows}<p id="none" hidden>見つかりませんでした。短い言葉で探すと、見つかりやすくなります。</p></div>
</nav>
<main id="papers">
{articles}
</main>"""
    return shell("KASUMI の論文", body, "index")


# ---------------------------------------------------------------- notes
FENCE = re.compile(r"(^```.*?^```[^\n]*$|`[^`\n]+`)", re.S | re.M)
MATHS = re.compile(r"\$\$(.+?)\$\$|(?<!\\)\$(?!\s)([^$\n]+?)\$", re.S)


def slug(text):
    text = re.sub(r"[^\w\- ]", "", text.strip().lower())
    return text.replace(" ", "-")


STYLES = {
    "bold": "BOLD", "script": "SCRIPT", "double-struck": "DOUBLE-STRUCK", "fraktur": "FRAKTUR",
    "sans-serif": "SANS-SERIF", "monospace": "MONOSPACE", "bold-italic": "BOLD ITALIC",
}


def styled(match):
    """Chrome ignores mathvariant. Use the letters that carry the style themselves."""
    tag, style, text = match[1], match[2], html.unescape(match[3])
    if style == "normal":
        return match[0]
    out = ""
    for letter in text:
        name = unicodedata.name(letter)
        found = re.fullmatch(r"(LATIN|GREEK) (CAPITAL|SMALL) LETTER (\w+)|DIGIT (\w+)", name)
        if not found:
            raise ValueError(f"no {style} form of {letter}")
        kind = f"{found[2]} {found[3]}" if found[2] else f"DIGIT {found[4]}"
        for whole in (f"MATHEMATICAL {STYLES[style]} {kind}", f"{STYLES[style]} {kind}",
                      f"{STYLES[style].replace('FRAKTUR', 'BLACK-LETTER')} {kind}"):
            try:
                out += unicodedata.lookup(whole)
                break
            except KeyError:
                continue
        else:
            raise ValueError(f"no {style} form of {letter}")
    # A single letter in mi would lean. These letters have one shape.
    return f'<{tag} mathvariant="normal">{out}<'


NAMES = "log|exp|sin|cos|ker|dim|det"


def formula(tex, block):
    """MathML for one formula, with the spacing a printed page would have."""
    tex = re.sub(r"\\(begin|end)\{aligned\}", r"\\\1{split}", tex.strip())
    tex = re.sub(r"(?<!\\)\\\n", r"\\ ", tex.replace("{smallmatrix}", "{matrix}"))
    out = convert(tex, display="block" if block else "inline")
    if re.search(r"<m[ino]>(&|&amp;|\\[^<]*)</m", out):
        raise ValueError(f"formula not understood: {tex}")
    out = re.sub(r'<(m[a-z]+) mathvariant="([a-z-]+)">([^<]*)<', styled, out)
    if re.search('mathvariant="(?!normal)', out):
        raise ValueError(f"letters not understood: {tex}")
    # These accents sit at the same height in Chrome and in WebKit.
    for plain, accent in (("0005E", "00302"), ("000AF", "0203E"), ("02015", "0203E"), ("0007E", "00303")):
        out = re.sub(rf"<mo[^>]*>&#x{plain};</mo></mover>", f'<mo stretchy="true">&#x{accent};</mo></mover>', out)
    out = re.sub(r"<mover[^>]*>", '<mover accent="true">', out)
    out = out.replace("<mo>&#x0002F;</mo>", '<mo lspace="0" rspace="0">&#x0002F;</mo>')
    out = re.sub(r'<mo(?: stretchy="false")?>&#x0007C;</mo>', '<mo stretchy="false" lspace="0" rspace="0">&#x0007C;</mo>', out)
    # A minus after an opening, a comma or a relation is a sign.
    out = re.sub(
        r"((?:<mrow>|<mtd[^>]*>|<mi />|<mo[^>]*>(?:&#x0002(?:8|C);|&#x0003[CDE];|&#x0226[45];|&#x0005B;|&#x0007[BC];)</mo>))"
        r"<mo>&#x02212;</mo>",
        r'\1<mo form="prefix" lspace="0" rspace="0">&#x02212;</mo>', out)
    thin = '<mspace width="0.17em"/>'
    out = re.sub(rf"(<mi>(?:{NAMES})</mi>)(?=<m[infsu])", rf"\1{thin}", out)
    out = re.sub(rf"(</m[inr][a-z]*>|&#x00029;</mo>)(?=<mi>(?:{NAMES})</mi>)", rf"\1{thin}", out)
    out = re.sub(r'<mo[^>]*>([A-Za-z]{2,})</mo>(?=<mo stretchy="false">&#x00028;)', r'<mo lspace="0.17em" rspace="0">\1</mo>', out)
    return re.sub(r"<mo(?: movablelimits=\"true\")?>([A-Za-z]{2,})</mo>", r'<mo lspace="0.17em" rspace="0.17em">\1</mo>', out)


def listed(tex):
    """The members of a list such as N=2, s=0, so that a line can end between them."""
    parts = re.split(r"(?<=,)\\[ \n]", tex)
    whole = all(p.count(a) == p.count(b) for p in parts for a, b in ("{}", "()", "[]", (r"\left", r"\right")))
    return parts if whole else [tex]


def note(folder, known):
    source = ROOT / "records" / folder / "README.md"
    kept = []

    def store(match):
        block = match[1] is not None
        maths = formula(match[1], True) if block else " ".join(formula(t, False) for t in listed(match[2]))
        kept.append(f'<div class="formula">{maths}</div>' if block else maths)
        return f"\n\n\ue000{len(kept) - 1}\ue001\n\n" if block else f"\ue000{len(kept) - 1}\ue001"

    parts = FENCE.split(source.read_text())
    text = "".join(p if i % 2 else MATHS.sub(store, p) for i, p in enumerate(parts))
    reader = MarkdownIt("commonmark", {"html": False}).enable("table").enable("strikethrough")
    tokens = reader.parse(text)
    heads, title, used = [], folder, {}
    for i, token in enumerate(tokens):
        if token.type == "heading_open":
            plain = "".join(c.content for c in tokens[i + 1].children if c.type in ("text", "code_inline"))
            key = slug(re.sub("\ue000\\d+\ue001", "", plain))
            used[key] = used.get(key, -1) + 1
            key += f"-{used[key]}" if used[key] else ""
            token.attrSet("id", key)
            if token.tag == "h1":
                title = plain
            elif token.tag == "h2":
                heads.append((key, plain))
        for child in token.children or ():
            if child.type == "link_open":
                turn(child, source.parent, known)
    body = reader.renderer.render(tokens, reader.options, {})

    def put(s):
        return re.sub("\ue000(\\d+)\ue001", lambda m: kept[int(m[1])], s)

    body = re.sub("<p>(\ue000\\d+\ue001)</p>", r"\1", body)
    body = put(body).replace("<table>", '<div class="wide"><table>').replace("</table>", "</table></div>")
    body = re.sub(r"<h1[^>]*>.*?</h1>", "", body, count=1, flags=re.S)
    return title, [(k, put(esc(t))) for k, t in heads], body, put(esc(title))


def turn(link, folder, known):
    """Point a link written for the repository at the built guide."""
    href = link.attrGet("href")
    if re.match(r"[a-z]+:|#", href):
        if href.startswith("http"):
            link.attrSet("rel", "noreferrer")
        return
    path, _, mark = href.partition("#")
    target = (folder / path).resolve()
    if target.name == "README.md" and target.parent.parent == ROOT / "records" and target.parent.name in known:
        link.attrSet("href", f"{target.parent.name}.html" + (f"#{mark}" if mark else ""))
        return
    if not target.exists():
        raise ValueError(f"{folder.name}: missing {href}")
    link.attrSet("href", os.path.relpath(target, OUT))
    if not target.is_relative_to(ROOT) or target.is_dir():
        link.attrSet("class", "outside")


def note_page(folder, made, paper, theme, facts, drawn):
    title, heads, body, shown = made
    contents = "".join(f'<a href="#{esc(k)}">{t}</a>' for k, t in heads)
    if paper:
        shown = phrased(paper["title"])
        pdf = f'<a class="ghost" href="../pdf/{folder}.pdf">{icon("pdf")}英語の論文<small>{facts["pages"]}ページ</small></a>'
        lead = (f'<header><p class="tag">{esc(theme["name"])}</p><div class="links">{pdf}</div></header><h1>{shown}</h1>'
                f'<p class="answer">{phrased(paper["answer"])}</p>{plate(paper, drawn)}')
        back = f'<a class="back" href="index.html#{folder}">{icon("back")}この論文の要点</a>'
    else:
        lead, back = f'<header><p class="tag">補足の資料</p></header><h1>{shown}</h1>', f'<a class="back" href="index.html">{icon("back")}論文の一覧</a>'
    return shell(
        re.sub("\ue000\\d+\ue001", "", paper["title"] if paper else title) + " · KASUMI の論文",
        f"""<nav id="list" aria-label="この解説の目次">
<header>{back}<button type="button" class="ghost round" id="tone" aria-label="明るさを切り替える">{icon('half')}</button></header>
<details id="contents" open><summary>目次{icon('down')}</summary>{contents}</details></nav>
<main class="note">{lead}
<div class="body">{body}</div></main>""",
        "reading",
    )


def fact(name):
    with pymupdf.open(ROOT / f"output/pdf/{name}.pdf") as document:
        return {"pages": len(document), "title": document.metadata["title"]}


def main():
    data = tomllib.loads((SOURCE / "papers.toml").read_text())
    papers = {p["id"]: p for p in data["papers"]}
    themes = {t["id"]: t for t in data["themes"]}
    if sorted(p["no"] for p in papers.values()) != list(range(1, 25)):
        raise ValueError("every paper needs one entry")
    facts = {name: fact(name) for name in papers}
    # Keep this reading list and its local-server manifest independent of
    # unrelated research reports added under records/.
    known = set(papers).union(data["supplements"])
    drawn = {}
    for name, paper in papers.items():
        with pymupdf.open(ROOT / f"output/pdf/{name}.pdf") as document:
            plot = figures.Plot(document, paper["figure"])
        drawn[name] = {kind: figures.draw(plot, paper["figure"], kind) for kind in figures.SHAPES}
    pages = {"index.html": index(data, facts, drawn)}
    for folder in sorted(known):
        paper = papers.get(folder)
        made = note(folder, known)
        pages[f"{folder}.html"] = note_page(
            folder, made, paper, paper and themes[paper["theme"]], facts.get(folder), drawn.get(folder))
    # The app serves exactly these files of the research folder.
    linked = set()
    for text in pages.values():
        for href in re.findall(r'href="(\.\./[^"#]+)', text):
            target = (OUT / html.unescape(href)).resolve()
            if not target.exists():
                raise ValueError(f"missing {href}")
            if target.is_relative_to(ROOT) and target.is_file():
                linked.add(target.relative_to(ROOT).as_posix())
    notes = len(pages) - 1
    for name in ("guide.css", "guide.js"):
        pages[name] = (SOURCE / name).read_text()
    pages["files.json"] = json.dumps(sorted(linked), indent=0) + "\n"
    old = {f.name: f.read_text() for f in OUT.glob("*.*")}
    if "--check" in sys.argv:
        stale = sorted(n for n in pages.keys() | old.keys() if pages.get(n) != old.get(n))
        if stale:
            sys.exit("out of date: " + ", ".join(stale))
    else:
        OUT.mkdir(parents=True, exist_ok=True)
        for name, text in pages.items():
            (OUT / name).write_text(text)
        for name in old.keys() - pages.keys():
            if name.endswith(".html"):
                (OUT / name).unlink()
    print(f"{len(papers)} papers, {notes} notes, {len(linked)} linked files, "
          f"{sum(len(t.encode()) for t in pages.values()) / 1e6:.1f} MB")


if __name__ == "__main__":
    main()
