// All fonts are included with the pinned compiler.
#let ink = rgb("#182b39")
#let teal = rgb("#00675e")
#let rust = rgb("#a33b14")
#let grey = rgb("#465b69")
#let rule = rgb("#bacbc9")
#let tint = rgb("#edf5f3")
#let label(body, color: teal) = text(
  font: "Libertinus Serif", weight: "bold", size: 8.8pt, fill: color, tracking: .6pt,
  upper(body))
#let head(body) = text(fill: teal, weight: "bold", body)
#let tight(body) = {
  set text(size: 9.7pt)
  set par(leading: 4.3pt, spacing: 5pt)
  body
}
#let lead(name, body) = block(breakable: false, width: 100%, above: 8pt, below: 8pt,
  inset: (left: 10pt, right: 8pt, top: 7pt, bottom: 7pt),
  stroke: (left: 1.7pt+teal), fill: tint, [#head(name)#h(.35em)#body])
#let proof(body) = [#emph[Proof.] #body#h(.35em)#box[$square.stroked.small$]]
#let ref(no, body) = block(above: 5pt, below: 5pt, width: 100%,
  grid(columns:(18pt,1fr), [#head("[" + str(no) + "]")], [#body]))
#let slot(title, body) = [#head(title)#h(.45em)#body]
#let caption(tag, body) = block(above: 5pt, below: 8pt, tight([#head(tag) #body]))
#let linebreak-section(n, title) = {
  pagebreak()
  heading(level:1)[#n#h(.65em)#title]
}
#let mini = text.with(size: 9pt, fill: grey)
#let mono = text.with(font: "DejaVu Sans Mono", size: 8.4pt)
#let paper(id: "", title: "", short: "", date: "", body) = {
  set document(title: title, date: none)
  set page(paper: "a4", margin: (x: 25mm, top: 24mm, bottom: 23mm),
    header-ascent: 26%, footer-descent: 28%,
    header: [
      #grid(columns:(1fr,auto), label("KASUMI   /   "+id),mini(short))
      #v(5pt)
      #line(length:100%,stroke:.48pt+rule)
    ],
    footer: [
      #line(length:100%, stroke:.48pt+rule)
      #v(3pt)
      #grid(columns:(1fr,auto), mini[Working paper #h(4pt)·#h(4pt) #date #h(4pt)·#h(4pt) Preprint for review],
        context text(fill:ink,size:10pt,weight:"bold",counter(page).display("1 / 1",both:true)))
    ])
  set text(font: "Libertinus Serif", size: 11.25pt, fill: ink, lang: "en", hyphenate:true)
  set par(justify:true, leading:5.65pt, spacing:7.6pt, first-line-indent:0pt)
  set list(indent: 4pt, body-indent: 6pt, spacing:5pt)
  set enum(indent: 4pt, body-indent: 6pt, spacing:5pt)
  set table(stroke:none, inset:(x:5.2pt,y:4.6pt), align:horizon,
    fill:(x,y)=>if y==0 {tint} else {none})
  show table.cell: set par(justify:false)
  show table.cell: set text(hyphenate:false)
  show table.cell.where(y:0):set text(weight:"bold",fill:teal)
  show math.equation: set text(size: 10.9pt)
  show math.equation.where(block:true): set block(above:6.2pt,below:6.2pt)
  show link: set text(fill:teal)
  show raw: set text(font:"DejaVu Sans Mono",size:8.4pt)
  show heading.where(level:1): set text(size:18pt, fill:ink)
  show heading.where(level:2): set text(size:13.2pt, fill:teal)
  show heading: set block(above:14pt,below:8pt)
  block(above:0pt,below:14pt,
    text(size:24pt, weight:"bold", hyphenate:false, tracking:-.1pt, title))
  body
}
