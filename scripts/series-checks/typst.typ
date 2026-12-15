// Check document for bench-incremental-series.py's typst series: one SVG
// page that uses text layout, math, tables, raw highlighting, counters and
// an outline, so that a broken link of typst shows in its output.
#set page(width: 16cm, height: auto, margin: 1cm, numbering: "1")
#set text(lang: "en", hyphenate: true)
#set par(justify: true)
#set heading(numbering: "1.1")

#outline()

= Text
#lorem(80)

Ligatures and kerning: office, affluent, AVA, Wave. Smart quotes: "quoted" and 'single'.
Emphasis _here_, *strong*, `inline raw`, a footnote#footnote[A note.] and a link to https://typst.app.

== Lists
+ First
+ Second
  - nested *one*
  - nested two
+ Third

= Math
The roots of $a x^2 + b x + c = 0$ are
$ x_(1,2) = (-b plus.minus sqrt(b^2 - 4 a c)) / (2 a). $
$ sum_(k=1)^n k = (n (n + 1)) / 2, quad integral_0^infinity e^(-x^2) dif x = sqrt(pi) / 2 $
$ mat(1, 2; 3, 4) vec(x, y) = vec(5, 6) $

= Tables
#table(
  columns: (auto, 1fr, auto),
  align: (left, center, right),
  table.header[*Name*][*Note*][*Value*],
  [alpha], [first row], [1.5],
  [beta], table.cell(colspan: 2)[spans two columns],
  [gamma], [last], [#calc.pow(2, 10)],
)

#let fib(n) = if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
Fibonacci: #range(12).map(fib).map(str).join(", ").

#figure(rect(width: 3cm, height: 1cm, fill: gradient.linear(red, blue)), caption: [A gradient])

= Code
```rust
fn main() {
    let words = ["typst", "bald"];
    for (i, word) in words.iter().enumerate() {
        println!("{i}: {word}");
    }
}
```

#context [This document has #counter(heading).final().first() top-level sections.]
