# Linker decisions for claimed LTO symbols

The plugin presents definitions and references before code generation.
Bald decides which archive members to claim, which definition prevails,
and which definitions the plugin must keep for native or dynamic users.

## Decisions checked in Lean

[DynLto](../verification/DynLto.lean) uses the plugin ABI numbers and
a [projection](../verification/DynLtoMir.lean) of the 130 blocks of
`bald_lto_resolution::resolve_one`. The translator reads branch targets,
switch arms and stored answer constants from normal development MIR.
All 51 switches have an edge-swap control. The model supplies the meanings
of the local predicates and lookups at each join. A separate body hash
catches changes to instructions outside that interpretation.

* `strongest` proves membership and dominance over every candidate in
  an arbitrary nonempty IR list. Loaded files dominate probes. Rank
  precedes size and size breaks COMMON ties. `tie` compares two extracted
  members by extraction order and otherwise uses input order. This
  pairwise rule need not be transitive across mixed kinds of input.
* `scriptWins` gives native preemption to overridden definitions.
  `noProbe` prevents inspection alone from publishing an IR definition
  on the ordinary route.
* `dispatch`, `reference`, `definition` and `preservation` characterize
  the projected answer for each symbol. These include COMDAT losers,
  LLD's absolute and overridden references, foreign plugin boundaries,
  competing COMMON, effective exclusion, shared references, explicit
  exports, partial links and the two IR-only visibility classes.

[DynLtoArchive](../verification/DynLtoArchive.lean) reads GCC's
`.gnu.lto_.symtab.*` summaries from ELF members. `physical` identifies
the two terminated strings and the offsets of kind, visibility, size
and slot. `coverage` proves contiguous parsing up to the declared end.
The [archive trace](dyn-archive.md) operates on those summaries together
with native symbol tables. `membership`, `provenance` and `complete`
connect selected inputs to plugin responses. Each response comes from
a concrete selected row. The checked multiset preserves all occurrences
and the total number of answers.

## Production checks

The [Rust probe](../verification/dyn_lto_probe.rs) invokes the public
resolution API for 9,600 two-claim cases, including 94 duplicate errors.
The [native harness](../verification/dyn_lto.py) makes 24 shared objects
from real slim GCC LTO members in two archive orders, GNU and LLD modes,
a version script, excluded libraries and ordinary exports. A forwarding
wrapper saves GCC's resolution input before invoking the real tool.
The harness matches plugin module IDs with input section suffixes. The
[Lean replay](../verification/DynLtoReplay.lean) checks 120 answers by
member, slot, symbol and resolution, rejects 240 altered or missing
answers and compares 60 extraction causes, exports and DT_NEEDED. The
last function is supplied by a native member or a retained shared
library. A fresh glibc process checks each linked function's result.

With modules on `LEAN_PATH`, GCC 14, the GCC plugin, GNU binutils and
the repository toolchain, run from the checkout.

```sh
python3 verification/dyn_lto.py --check
cargo build --locked -p bald-elf --features lto
python3 verification/dyn_lto.py --linker target/debug/bald-elf
```

## Boundaries

The per-key settlement model assumes prepared canonical keys and
successful duplicate checks. GNU unique and specialized COMMON histories
supply override answers. The general answer proof consumes the results
of visibility merging, script classification, key normalization, COMDAT
and plugin ownership queries. The integrated archive path derives a
narrower set of these facts for ungrouped GCC symbols, distinct plain
definitions, one plugin, x86-64 little-endian objects, an ordinary
short-name archive and one summary per claimed object. It receives the
script policy and available DSO names. The wrapper, extraction report
comparison, compiler text translator and native harness are trusted.
LLVM summary decoding, arbitrary mixed plugin histories, generated object
rescans, generated code and plugin execution are outside that composition.
