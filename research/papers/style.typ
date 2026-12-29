// The common page of every KASUMI paper. All fonts come with the compiler.
//
// The text runs in one column of about 75 characters. Everything with a
// number (sections, theorems, figures, references) hangs in the margin to its
// left, so a reader can find it by looking down the edge. Figures, tables and
// wide formulas use both. A mention such as "Theorem 2" or "[3]" is a link.
#let ink = rgb("#1b2229")
#let teal = rgb("#00706a")
#let rust = rgb("#b0401a")
#let grey = rgb("#5d6871")
#let rule = rgb("#cfd6d8")
#let tint = rgb("#f3f6f6")
#let panel = rgb("#f3f6f5")
#let hang = 28mm
#let column = 132mm

#let head(body) = text(fill: teal, weight: "bold", body)
#let mini = text.with(size: 9pt, fill: grey)
#let mono = text.with(font: "DejaVu Sans Mono", size: .78em, region: "zz")
#let small(body) = {
  set text(size: 9.7pt)
  set par(leading: 5pt, spacing: 7pt)
  body
}

// ---- reading the numbers written in the sources
#let plain(c) = {
  if type(c) == str { c }
  else if c == none { "" }
  else if c.func() == smartquote { "'" }
  else if c.has("text") { plain(c.text) }
  else if c.has("children") { c.children.map(plain).join("") }
  else if c.has("body") { plain(c.body) }
  else if c.has("child") { plain(c.child) }
  else { " " }
}
// [2.1#h(.45em)Title] is stored as its number and its title.
#let parts(body) = {
  if body.has("children") {
    let i = body.children.position(x => x.func() == h)
    if i != none {
      return (plain(body.children.slice(0, i).join()).trim(), body.children.slice(i + 1).join())
    }
  }
  (none, body)
}
#let trimmed(body) = {
  if type(body) == content and body.has("children") {
    let c = body.children
    while c.len() > 0 and (c.first() == [ ] or c.first().func() == parbreak) { c = c.slice(1) }
    c.join()
  } else { body }
}
#let anchor(key) = [#metadata(key)<anchor>]
// Text set into the margin, on the baseline of the line it starts.
#let aside(body) = [#h(-hang)#box(width: hang, body)#h(0pt, weak: true)]
#let in-column(size) = calc.abs(size.width - column) < 2pt
#let wide(body) = layout(size => if in-column(size) { pad(left: -hang, body) } else { body })
// A figure drawn on the 160 mm of margin and column together.
#let drawing(..size, body) = block(sticky: true, breakable: false, above: 17pt, below: 9pt,
  wide(block(width: 100%, ..size, body)))

// ---- the parts of a paper
#let named = regex("^((?:Theorem|Proposition|Lemma|Corollary|Definition|Algorithm|Example|Claim) (?:[A-Z]\.)?\d+[a-z]?(?:\.\d+)?)\.?[\s·]*(.*)$")
#let tag-of(name) = {
  let s = plain(name).trim()
  let m = s.match(named)
  if m != none { (m.captures.at(0), m.captures.at(1)) }
  else if s.len() < 15 { (s.trim(".", at: end), "") }
  else { (none, name) }
}
#let lead(name, body) = {
  let (tag, title) = tag-of(name)
  let content = {
    if tag != none [#anchor(tag)#aside(text(size: 9.9pt, weight: "bold", fill: teal, tag))]
    if title != "" [#text(weight: "bold", title)#h(.4em)]
    trimmed(body)
  }
  layout(size => if in-column(size) {
    pad(left: -hang, block(breakable: false, width: 100%, above: 15pt, below: 15pt, fill: panel,
      radius: 5pt, outset: (x: 10pt), inset: (left: hang, y: 11pt), content))
  } else {
    block(breakable: false, width: 100%, fill: panel, radius: 5pt, inset: 9pt, [#head(name)#h(.35em)#body])
  })
}
#let proof-mark = aside(text(size: 9.9pt, style: "italic", fill: grey)[Proof])
#let proof(body) = [#proof-mark#trimmed(body)#h(.35em)#box[$square.stroked.small$]]
#let slot(title, body) = if plain(title) == "Proof." [#proof-mark#trimmed(body)] else [#text(weight: "bold", title)#h(.45em)#body]
#let caption(tag, body) = layout(size => {
  let key = plain(tag).trim().trim(".", at: end)
  let inside = in-column(size)
  block(above: 8pt, below: 18pt, small(text(fill: grey, if inside [
    #anchor(key)#aside(text(weight: "bold", fill: teal, key))#trimmed(body)
  ] else [#anchor(key)#head(tag) #body])))
})
#let tight(body) = small(body)
#let ref(no, body) = block(above: 7pt, below: 7pt, width: 100%, breakable: false,
  small[#anchor("[" + str(no) + "]")#aside(text(fill: teal, weight: "bold", "[" + str(no) + "]"))#trimmed(body)])
#let linebreak-section(n, title) = heading(level: 1)[#n#h(.65em)#title]
#let abstract(body) = [#aside(text(size: 9.9pt, weight: "bold", fill: teal)[Abstract])#trimmed(body)#parbreak()]

// ---- links from the text to what it mentions
// Inside headings, contents, code and links nothing becomes a link again. The
// region of the text carries this mark, because a state would not settle.
#let quiet(body) = { set text(region: "zz"); body }
#let is-quiet() = text.region != none and lower(text.region) == "zz"
#let mention = regex("(?:WP \d+(?: \[\d+\])?,? |\[?\d+, )?\b(?:Sections?|Appendix|Appendices|Theorems?|Propositions?|Lemmas?|Corollary|Corollaries|Algorithms?|Tables?|Figures?) (?:[A-Z](?:\.\d+)*\b|\d+[a-z]?\b(?:\.\d+)*)(?: (?:of|in) (?:KASUMI |the )?(?:WP|\[))?")
#let jump(it, find) = context {
  let here-is = here().position()
  let goal = if is-quiet() { none } else { find() }
  // A number does not link to itself.
  if goal == none or (goal.position().page == here-is.page and calc.abs(goal.position().y - here-is.y) < 14pt) { it }
  else { link(goal, it.text.replace(" ", sym.space.nobreak)) }
}
#let anchored(key) = {
  let m = query(<anchor>).filter(a => a.value == key)
  if m.len() > 0 { m.first().location() }
}
#let mentions(it) = {
  let words = it.text.split(" ")
  // Another paper's theorem, as in "WP 02, Section 2" or "[3, Theorem 1]".
  if words.first() == "WP" or words.first().ends-with(",") or words.last() in ("WP", "[") { return it }
  let kind = words.first().replace("Corollaries", "Corollary").replace("Appendices", "Appendix").trim("s", at: end)
  jump(it, () => if kind in ("Section", "Appendix") {
    let m = query(heading).filter(x => parts(x.body).first() == words.at(1))
    if m.len() > 0 { m.first().location() }
  } else { anchored(kind + " " + words.at(1)) })
}

#let contents = context {
  let list = query(heading.where(level: 1))
  if list.len() < 4 { return }
  set text(size: 10.2pt, region: "zz")
  set par(justify: false, leading: 5pt)
  block(above: 20pt, below: 0pt, width: 100%, {
    [#aside(text(size: 9.9pt, weight: "bold", fill: teal)[Contents])]
    v(-1em - 1.6pt)
    for x in list {
      let (n, title) = parts(x.body)
      block(above: 6.4pt, below: 0pt, link(x.location(), text(fill: ink, grid(
        columns: (20pt, 1fr, 24pt),
        text(fill: grey, n), title, align(right, text(fill: grey, str(counter(page).at(x.location()).first())))))))
    }
  })
}
#let current-section() = {
  let page = here().page()
  let list = query(heading.where(level: 1))
  let on = list.filter(x => x.location().page() <= page)
  let first = on.filter(x => x.location().page() == page)
  // The section that is open at the top of the page.
  let top = if first.len() > 0 and first.first().location().position().y < 40mm { first.first() } else {
    let before = on.filter(x => x.location().page() < page)
    if before.len() > 0 { before.last() } else { return }
  }
  let (n, title) = parts(top.body)
  [#n#h(.6em)#title]
}

#let paper(id: "", title: "", short: "", date: "", body) = {
  set document(title: title, date: none)
  set page(paper: "a4", margin: (left: 25mm + hang, right: 25mm, top: 25mm, bottom: 24mm),
    header-ascent: 34%, footer-descent: 34%,
    header: context if here().page() > 1 {
      quiet(pad(left: -hang, mini(grid(columns: (hang, 1fr), text(weight: "bold", fill: ink, id), current-section()))))
    },
    footer: context pad(left: -hang, mini(grid(columns: (1fr, auto),
      [#short #h(3pt)·#h(3pt) #date #h(3pt)·#h(3pt) Preprint for review],
      text(fill: ink, size: 10pt, counter(page).display("1 / 1", both: true))))))
  set text(font: "Libertinus Serif", size: 11.3pt, fill: ink, lang: "en", hyphenate: true)
  set par(justify: true, leading: 7.1pt, spacing: 12pt, first-line-indent: 0pt)
  set list(indent: 2pt, body-indent: 7pt, spacing: 8pt)
  set enum(indent: 2pt, body-indent: 7pt, spacing: 8pt)
  set table(inset: (x: 5.2pt, y: 5pt), align: horizon,
    stroke: (x, y) => (bottom: if y == 0 { .8pt + ink } else { .4pt + rule }))
  show table.cell: set par(justify: false)
  show table.cell: set text(hyphenate: false)
  show table.cell.where(y: 0): set text(weight: "bold")
  show table: it => block(sticky: true, breakable: false, above: 13pt, below: 10pt, wide(it))
  // Figures are drawn 160 mm wide.
  show box.where(width: 100%): it => block(sticky: true, breakable: false, above: 17pt, below: 9pt, wide(it))
  // Commands
  show block.where(fill: tint): set par(justify: false, leading: 6pt)
  show math.equation: set text(size: .985em)
  show math.equation.where(block: true): it => block(width: 100%, above: 10pt, below: 10pt, layout(size =>
    if in-column(size) and measure(it).width > size.width { pad(left: -hang, it) } else { it }))
  show link: it => {
    let look = if type(it.dest) == str { text.with(fill: teal) } else { underline.with(stroke: .5pt + rule, offset: 2.4pt) }
    context if is-quiet() { it } else { quiet(look(it)) }
  }
  show raw: set text(font: "DejaVu Sans Mono", size: .78em)
  show raw: quiet
  show heading: it => {
    let (n, title) = parts(it.body)
    let (size, above, below) = ((17.5pt, 30pt, 13pt), (12.6pt, 21pt, 10pt)).at(it.level - 1, default: (11.3pt, 16pt, 8pt))
    set par(justify: false, leading: 6pt)
    block(above: above, below: below, sticky: true, width: 100%, text(size: size, weight: "bold", hyphenate: false, region: "zz", {
      if n != none { aside(text(fill: teal, weight: if it.level == 1 { "bold" } else { "regular" }, n)) }
      title
    }))
  }
  show mention: mentions
  show regex("\[\d+\]"): it => jump(it, () => anchored(it.text))

  pad(left: -hang, {
    text(size: 9.9pt, fill: grey)[KASUMI working paper #id.trim("WP ", at: start)]
    block(above: 12pt, below: 0pt, {
      set par(justify: false, leading: 7pt)
      text(size: 25pt, weight: "bold", hyphenate: false, tracking: -.2pt, title)
    })
  })
  v(22pt)
  // The abstract, then the contents, then the text.
  let all = if body.has("children") { body.children } else { (body,) }
  let i = all.position(x => x.func() == heading)
  if i == none { i = 0 }
  all.slice(0, i).join()
  contents
  all.slice(i).join()
}
