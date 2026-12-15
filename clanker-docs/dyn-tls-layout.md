# From Bald output sections to x86-64 TLS addresses

[The header proof](dyn-headers.md) derives the TLS program header
location and checks the file allocation bounds. [Placement](dyn-place.md)
supplies the ordered group walk for the covered layout policies.

[The extractor](../verification/dyn_tls_layout.py) compiles the production
crates with rustc dev MIR. [The generated Lean
definitions](../verification/DynTlsLayoutMir.lean) cover the section walk,
header reservation predicate, ELF64 program header, x86-64 thread pointer
and the arithmetic behind TP and DTP relocations.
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

The extraction pins 14 normal MIR control-flow graphs. It follows the
short-circuit predicates, decodes scalar definitions between iterator cuts
and reads struct projections and ELF constants. Seven controls alter
comparisons, extrema, fields, base choice or rounding. Each alteration
must change the generated Lean and fail the reviewed graph check.

## What Lean establishes

The names below belong to `Relr.Dynamic.TlsLayout`.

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
python3 verification/dyn_tls_layout.py --check
python3 verification/dyn_tls_layout.py --linker target/debug/bald-elf
```

[The replay](../verification/DynTlsLayoutReplay.lean) reads the section
headers directly from 16 Bald-linked executables in ld.bfd and ld.lld
modes. It compares the full PT_TLS headers and templates, and 84 applied
32-bit and 64-bit fields in code and data. The matrix covers absent TLS,
initialized-only and NOBITS-only layouts, both orders of alignment
magnitude, page alignment and a custom linker script. It rejects 220
mutations of actual output fields and template bytes.

The trusted boundary includes rustc, the MIR projection, the iterator and
getter contracts, and the already placed output sections. Arithmetic
proofs concern the normal paths under the stated width conditions.
The replay uses fixtures with LMA equal to VMA and genuine section
inputs. The general section proof allows a separate LMA. Script order,
input-to-output merging, adjacency validation, the location of the
program-header slot and upstream weak-symbol decisions are inputs to
this slice. The replay tests defined symbols. It does not exercise every
linker-script or diagnostic path.
