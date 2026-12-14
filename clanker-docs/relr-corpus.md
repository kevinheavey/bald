# From input object bytes to loader observations

For the x86 object format described below, Lean can predict the observed
words **before linking**. The prediction uses the original relocatable
objects. Every linked image accepted against those bytes gives exactly
that prediction at every load bias and under every ordering of the
dynamic relocations.

A constant is observed as its word value with zero visits. A pointer
is observed as its displacement from the runtime address of a common
anchor with one visit. Both use arithmetic modulo the word width. This
makes comparison meaningful when the addresses, relative order of
contributions, placement of dynamic tables and choice of packing all
differ.

## What the checker proves

[RelrObjects](../verification/RelrObjects.lean) defines a static
relocation model over raw ET_REL bytes. Its `plan` function reads the
section headers, symbol and string tables, static relocation tables
and input data. It finds each target's displacement within the input
defining the anchor. For each named input array, the symbol size
determines the slot count. Each static record consumes exactly its
slot. Unmatched, repeated or out-of-order records fail the check.

Given a linked image, `resolve` reads the output symbol table for its
placement addresses and checks the spacing of the target definitions.
An absolute input reference yields a symbol-free dynamic relative
relocation. If RELR is present, even addresses use RELR and odd addresses
remain in the unpacked table. On i386 the static addend comes from the
input word. On x86-64 it comes from the static RELA entry, even when
the dynamic relocation uses an implicit addend.

[RelrCorpus](../verification/RelrCorpus.lean) sorts fields by address
for the [physical image checker](relr-files.md) and proves that the
same loaded memory gives the predicted observations in the original
source order. In particular, moving one input after another does not
require a caller-provided inverse permutation.

The entry point `Relr.Elf.Objects.auditObjects` requires agreement between
this static computation, the linked file and the generator's expectations.
Three theorems describe acceptance.

- `object_sound` gives the physical audit and the slot-by-slot result.
  An unrelocated slot keeps its constant. A relocated slot holds the
  runtime symbol address plus the static addend. This includes the
  exact visit count for each slot.
- `object_prediction` shows that the entire returned vector is a
  function of the input object bytes alone. It removes the output's
  placement addresses and packing choices from the result.
- `object_equivalent` relates any two accepted images for the same
  ordered input bytes. Each can choose its own bias, schedule, placement
  and packing. Equal observations follow from acceptance. No equality of
  signatures, symbols' final addresses or manifests is assumed.

## Scope

The reader supports the corpus's little-endian i386 and x86-64 ELF
subset. The five input objects contribute `odd`, `north`, `east`,
`south` and `west` in that logical order. Each has one nonempty
writable allocated section containing one named array of whole words.
Input relocations for that section must be in slot order, either
R_386_32 in REL or R_X86_64_64 in RELA. All three targets reside in
one read-only contribution of the second object. The strong definitions
are `target` and `tail`. The weak definition is `pivot`. Each must
have a unique defining symbol. The assumptions cover neither arbitrary
symbol resolution nor competing weak definitions.

This mode requires regular section counts, static symbols and symbol
names shorter than 128 bytes. The output symbol table determines which
addresses to observe. The dynamic reader independently uses the program
headers and dynamic directory to find the relocations and their mapped
bytes. The [original file check](relr-files.md) still works without
section headers. The object check concerns the named words, their
relocation records and the modeled dynamic load. Code references,
unwind records, padding, OS execution and the correspondence of the
static reader to a complete ELF implementation are outside its claim.
The theorem does not assert that a linker always produces an accepted
file or that every rejected file would fail to load.

## Exercising real links

[The generator](../verification/relr_corpus.py) produces four histories
of 64 states. Every step uses identical object bytes for all routes
at that width. It saves a separate snapshot for Lean before the next
replacement. GNU ld.bfd and fresh Bald links run packed and unpacked
at each width. ELF64 adds both incremental routes, with link statistics
checked to distinguish replacements and the mandatory fallback when
the first packed site arrives. The x86-64 program reports the actual
loaded words plus a PC-relative observation of the anchor. The i386
checks read file bytes without requiring a 32-bit runtime.

| History | Edits | Fields checked | Dynamic relocations |
| --- | --- | ---: | ---: |
| Parity | Move labels through all eight byte residues. Alternate packed and residual records, including emptying a packed table. | 44,160 | 43,480 |
| Windows | Move two addresses independently across the end of successive 31-bit or 63-bit bitmap windows. | 270,464 | 8,200 |
| Resize | Change the last contribution's leading space and alignment while also changing the active sites. | 44,160 | 21,640 |
| Binding | Move weak and strong definitions while keeping three arrays and the entry object unchanged after the first edit. | 44,160 | 26,470 |

The full local run checked 2,560 linked images, 402,944 fields and
99,790 relocations. It executed all 1,536 ELF64 files and checked
1,024 i386 files. The incremental histories included 500 replacements,
eight initial links and four fallbacks. In 221 files, at least one
field physically preceded an earlier field in source order.

[Control cases](../verification/relr_corpus_controls.py) vary the
original objects while keeping the linked output fixed. They cover
header and table bounds, bad links between sections, conflicting
definitions, relocation kinds and symbols, static addends, duplicate
slots, source order and constants. The checker must still accept an
unused padding change and, on x86-64, an altered original destination
of an explicit static relocation. The local run accepted five controls
and rejected 44 invalid cases for the expected reasons.

## Reproduction

Run `scripts/check-relr-proof.sh --images` with the [file check's
prerequisites](relr-files.md#reproduction-and-evidence). To rerun just
the new corpus with the compiled Lean modules on `LEAN_PATH` and a
local linker build, use

```sh
python3 verification/relr_corpus.py --linker target/debug/bald-elf
```

Use `--quick` for four steps per history or `--history windows` for
one family. The parity history includes the object controls.
