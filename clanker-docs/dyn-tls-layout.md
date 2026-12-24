# From Bald output sections to x86-64 TLS addresses

[The header proof](dyn-headers.md) derives the TLS program header
location and checks the file allocation bounds. [Placement](dyn-place.md)
supplies the ordered group walk for the covered layout policies.

[The functional proof](../verification/aeneas/DynTlsRefines.lean)
relates Aeneas's translation of the production x86-64 section walk to
[the shared contract](../verification/DynTlsLayoutMir.lean).
[Operand and branch checks](../verification/aeneas/control/Tls.lean)
cover the ELF64 header, script clipping and static relocation arithmetic.
[The proofs](../verification/DynTlsLayout.lean) start at the placed
`OutputSection` list. They connect that list to the byte ranges used by
the [TLS loader](dyn-tls.md).

## Production paths

| Rust source | Extracted behavior |
| --- | --- |
| [bald-layout-segments](../crates/bald-layout-segments/src/lib.rs) | `tls_layout_in` selection, initialization, minimum-address updates and maximum extents, `has_tls_sections_in` reservation, `tls_file_size` script clipping |
| [bald-arithmetic](../crates/bald-arithmetic/src/lib.rs) | `align_up_pow2` wrapping addition and low-bit clearing |
| [bald-output-patch](../crates/bald-output-patch/src/lib.rs) | The PT_TLS constructor inside `write_elf_headers`, field order and widths from the ELF ABI crate |
| [bald-output-apply-x86-64](../crates/bald-output-apply-x86-64/src/tls.rs) | `apply_offset` TP and DTP arithmetic, executable-section base choice, field widths and the LLD `local_offset` bias |

[The manifest](../verification/aeneas/control/tls.txt) identifies the
additional Charon programs. The checks read comparisons, extrema,
header fields, base choices and rounding operands. They test mutations
of those operands and reverse the successors of the branch decisions.

## What Lean establishes

The names below belong to `Relr.Dynamic.TlsLayout`.

* `Extracted.segment` proves that the actual `tls_layout_in` returns
  the expected optional header and thread pointer for x86-64.
  Each selected section must have a representable exclusive end and
  zero or power-of-two alignment. The empty case returns no header and
  a zero pointer. `Extracted.reservation` proves `has_tls_sections_in`
  for every input slice. Both include the Rust input and NOBITS tests.
  [IteratorStream](../verification/aeneas/IteratorStream.lean) follows
  the input slice, once and chain states through the first exhaustion.
  [IteratorIndex](../verification/aeneas/IteratorIndex.lean) and
  [DynTlsFilter](../verification/aeneas/DynTlsFilter.lean) follow the
  enumerated slice through `filter_map`. A section assigned to PT_TLS
  by index is included even when empty. The proof allows any member list,
  including duplicates, and checks membership before removing any sections.
  `Mir.ordinary` recovers the original model for an empty member list.

* `selection` and `absent` distinguish contributions to the size
  calculation from the decision to reserve a program header. GNU can
  include nonempty script-generated TLS data in the size calculation
  while declining to reserve a header on that data alone. LLD can count
  empty sections with inputs.
* `envelope` and `ranges` prove that the first section with minimum
  address supplies the VMA, physical address and file offset. The
  memory end covers every selected section. The initialized end covers
  the file-backed ones. These bounds and the maximum alignment (at least
  one) are tight, including ties and unsorted sections. NOBITS-only
  groups have no file payload.
* `width` derives the bounds on end arithmetic and ELF words from local
  placement checks, including power-of-two alignment. `fileBound`
  covers the file extent including holes given a linear placement of
  initialized sections. `serialized` recovers the eight fields from the
  56-byte little-endian program header, including PT_TLS and PF_R.
* `scripted` characterizes the separate LLD script calculation by a
  necessary and sufficient bound on each included section. It clips at
  the memory end and uses actual file offsets. Its input is the ordered
  prefix through the last TLS section.
* `initialized` connects each initialized section byte to its file
  location and its relocated address. `zero_fill` proves that bytes in
  sections beyond the initialized end are zero even when other file data
  follows. An interior NOBITS range is not automatically a zero tail.
* `rounded` covers the wrapping 64-bit mask calculation. With room for
  alignment, `placement` identifies the least aligned TP at or above the
  memory end, including a misaligned start. `staticBlock` builds an
  accepted variant-II block at a supplied thread pointer and proves
  installation of its post-relocation bytes.
* `dispatch` captures the GNU executable-code LD-to-LE base change.
  `signed32` gives the exact condition for lossless signed truncation.
  `offsetAgreement` connects the computed TP and DTP fields for ordinary
  definitions to GD, IE and TLSDESC addressing, including negative RELA
  addends and the LLD local relaxation with the usual -4 addend.

## Reproduction and limits

From the repository root, with the Lean dependencies on LEAN_PATH, run

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_tls_layout_native.py --linker target/debug/bald-elf
```

[The replay](../verification/DynTlsLayoutReplay.lean) reads the section
headers directly from 16 Bald-linked executables in ld.bfd and ld.lld
modes. It compares the full PT_TLS headers and templates, and 84 applied
32-bit and 64-bit fields in code and data. The matrix covers absent TLS,
initialized-only and NOBITS-only layouts, both orders of alignment
magnitude, page alignment and a custom linker script. It rejects 220
mutations of actual output fields and template bytes.

The trusted boundary includes rustc, Charon, Aeneas, the standard library
models and the already placed output sections. The script and static
relocation checks use selected successful paths. Arithmetic
proofs concern the normal paths under the stated width conditions.
The replay uses fixtures with LMA equal to VMA and genuine section
inputs. The general section proof allows a separate LMA. Script order,
input-to-output merging, adjacency validation, the location of the
program-header slot and upstream weak-symbol decisions are inputs to
this slice. The replay tests defined symbols. It does not exercise every
linker-script or diagnostic path.
