# Program headers and file allocation

The linker chooses a program-header count before placing the first
section. A separate path assembles the headers. A mismatch can put the
first data write inside the header table, even if all section writes are
mutually disjoint.

## From reservation to publication

[HeaderOrder](../verification/aeneas/control/HeaderOrder.lean) follows
the typed additions in `bald-layout-assign-sections` and the iterator
chains in `bald-output-patch` independently. Lean proves that these
expressions give the reservation count and the BFD or LLD group order
in the model. The feature values, group contents, prefix, LOADs and
spare slots are inputs. The count assumes the checked arithmetic succeeds.

[Records](../verification/aeneas/control/Records.lean) compares both
classes with the sizes and field offsets rustc chose for 13 ELF structs.
[Headers](../verification/aeneas/control/Headers.lean) checks visibility,
the RISC-V insertion point, PGSTE, the count limit and mapping predicate.
It checks the allocation operands, including the section-name and
extended-index alignments, and proves the final size and section-count
equations for the selected successful operations.

[HeaderVisibility](../verification/aeneas/control/HeaderVisibility.lean)
checks the filter captures, the promoted NMagic constant and the arguments
that `prepare` passes to `has_phdr_header`. Lean proves that the extracted
Boolean tree, given the magic comparison and captured flags, retains exactly
the interpreter entries specified by the model.

[DynHeaderRefines](../verification/aeneas/DynHeaderRefines.lean) connects
three functional translations to the same model.

* `programHeader` supplies Rust's derived equality for Magic to the filter
  and passes the resulting presence bit to the translated `has_phdr_header`.
  It proves the PT_PHDR decision for every combination of interpreter
  presence, linker mode, headerless flag and the three Magic variants.
* `sizes` proves the ELF header, program header, section header and symbol
  sizes for all 21 targets against the wire model. Charon's `--consts values`
  uses rustc's evaluated ELF32 and ELF64 records for the extraction target.
  The proof covers their consumers. The independent layout checks above
  cover the initializers.
* `slack` proves that `room` returns half the input size rounded down plus
  65,536 bytes without overflow for every `u64`. The allocation model uses
  this value for nonempty debug sections with slack enabled.

[DynHeaders](../verification/DynHeaders.lean) proves the following
properties of [these definitions](../verification/DynHeadersRust.lean).

* `counted` equates the two counts for any number of LOADs, notes,
  attributes and spare slots. GNU MBIND headers are BFD-only. The inputs
  describe the final feature choices, including any unused slots
  converted to spares. `spare` proves the complete trailing PT_NULL run.
* `slot`, `apart` and `extent` prove the origin, stride, disjointness
  and upper bound for every entry, including the generic bounds for a
  script-supplied PHDRS table. The ordinary count limit is 65,534.
* `tls_index` derives the position of PT_TLS. For example, BFD places
  the dynamic header and notes before TLS. LLD puts them after TLS.
  `tls_bytes` recovers the eight ELF64 little-endian fields at that
  computed location in a byte store.
* `seeded` starts the [LOAD walk](../verification/DynPlaceLoad.lean)
  at the image base and file offset zero. It proves the first LOAD
  contains the reservation and its file-backed rows follow the table.

[DynHeadersAlloc](../verification/DynHeadersAlloc.lean) advances the
file cursor through non-allocated sections. It handles NOBITS,
alignment and optional incremental room for nonempty debug sections.
The tail takes the effective symbol-table selection, including any
retention for relocation sections, and the symbol, string, name and
section counts. It accounts for extended symbol indices, stripping and
omitted section headers. `tail` proves separation of the tail regions.
`allocated`, `member` and `composed` bound the reservation, every LOAD
and each retained file-backed row by the computed content split and
the total allocation. The checked model rejects a total of 2⁶³ bytes
or more to keep offsets within a 64-bit host slice.

[DynHeadersFinal](../verification/DynHeadersFinal.lean) joins these
results. `last_load` identifies the allocation input with the final
LOAD cursor. `address` derives the advertised table address from the
first covering LOAD. `separated` extends the lower bound past the first
LOAD to writes inside **any** live file-backed row. `tls_in_file`
proves that the computed PT_TLS bytes fit in the allocation and survive
subsequent section and tail writes. The caller identifies those writes
by their containing rows or tail intervals. No separate assumption of
disjointness from PT_TLS is needed.

These placement results use a header-bearing first LOAD, a successful
placement walk, normal header count and checked arithmetic. They take
the groups, TLS layout inputs and tail metadata as given. A script
replacing PHDRS supplies its own order and final count. In particular,
LLD's removal of memberless script LOADs happens after reservation and
leaves the ordinary count projection unchanged. The TLS byte result requires
representable effective fields from the TLS layout, including agreement
after physical-address or file-size adjustments. It does not prove those
adjustments, section discovery, arbitrary streaming schedules or the
host file operations.

## Checks

Run the [Aeneas checks](aeneas.md) and image replays from the checkout.

```sh
scripts/check-aeneas.sh /path/to/aeneas
scripts/check-relr-proof.sh --images
```

The checks change branch directions, field layouts, header groups and
operands to test sensitivity to ordering, widths, alignment, extended
numbering and the table origin. The native test links 41 data
DSOs across 21 BFD and 20 LLD targets, and 18 x86-64 static, PIE and
shared images with TLS, notes and varying table options. It also checks
the oversized-header diagnostic in each mode.
[Lean replay](../verification/DynHeadersReplay.lean) reads the actual
file bytes in target order, checks the program-header sequence,
coverage, spare bytes, TLS fields and allocation tail, then rejects 431
modified files. The replay reconstructs section and symbol counts from
the emitted section table when present. It checks the consistency of
the geometry independently of the source extraction.
