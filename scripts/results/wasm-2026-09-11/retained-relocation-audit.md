# Retained relocation and debug-mode audit

Starting baseline: `01696e9e`. This pass continues the
[driver compatibility audit](wasm-ld-compatibility-audit.md) with valid custom
metadata and signed relocation addends. The reference is the same pinned
Emscripten LLVM 22 build; the ordinary differential suite also covers LLVM 18.

## Confirmed valid-input failures repaired

- `R_WASM_FUNCTION_OFFSET_I32` and `R_WASM_FUNCTION_OFFSET_I64` with addend `-1`
  worked without retained relocations but failed under `--emit-relocs`. The
  final relocation writer subtracted two unsigned addresses before converting
  to a signed addend. It now performs signed arithmetic. The test also checks a
  positive addend after a compressed call operand, verifying that `7` becomes
  `3` while `-1` stays `-1`.
- `R_WASM_SECTION_OFFSET_I32` with a negative input addend failed under
  `--emit-relocs` because the custom-string lookup required an unsigned
  addend even for non-string custom sections. The writer now uses the same
  conditional string lookup as ordinary relocation application, falling back
  to signed rebasing. The fixture places four bytes before the target section:
  an input addend of `-1` must become a final section-relative offset of `3`.

Both fixtures are valid reference-linkable objects and execute `result() == 42`.
They check patched metadata bytes, not just exit status. Both memory widths and
direct/partial routes are covered. Function-offset tests additionally cover
compression and inspect the retained signed addends. The uncompressed reference
is used for the custom function-offset oracle because LLVM's compression of
custom-section addends has a separately documented discrepancy.

New regressions in `scripts/test-wasm.py`:

- `test_retained_function_offset_signed_addends`
- `test_retained_section_offset_negative_addend`

## Guards examined but not removed

LLVM 22's `lld/wasm/InputChunks.cpp` explicitly rejects fixed-width
function-offset relocations inside compressed code. That is distinct from the
supported custom-section relocations above; bald's corresponding guard is not
removed on the basis of this audit.

A reference probe using the existing `test_passive_data_bulk_memory` fixture's
object shape (one passive data segment, `memory.init`, no GC types) links with
LLVM 22, both normally and with `--emit-relocs`, but the emitted module fails
Node validation with an invalid data-segment index. A second probe using
`array.new_data` and a GC array type is rejected by the reference as having
unmodeled reference or GC types. These probes do not establish working upstream
support for the passive-segment/retained-relocation combinations. Bald's normal
runtime support is unchanged; its retained-relocation guards remain explicit.

Segment-index growth inside inputs described by retained DWARF is still an
open limitation. Removing that guard requires correct updates to debug ranges
and line programs, not just relocation offsets. This pass does not claim that
those debug transformations or all core-object forms have been implemented.

## Follow-up: unrelated debug information no longer blocks growth

The guard previously rejected any instruction growth if *any* active input
contained retained DWARF. It now protects the inputs containing that DWARF and
the inputs targeted by its function-offset relocations, resolved through the
normal symbol-resolution path. Other inputs can grow: relocation adjusts the
debugged functions' bases, while their internal instruction distances remain
unchanged. Both final and partial linking use the same protection calculation.

Two added GC-suite regressions cover this distinction in wasm32 and wasm64:

- Real Clang DWARF follows a growing, non-debug input. Direct and partial links
  execute successfully; every low/high PC and line-table address (including the
  end-sequence boundary) moves by the expected one byte. LLVM verifies DWARF
  using a copy omitting the declarative element section its object reader
  cannot parse; code and DWARF payloads are unchanged, and Node executes the
  original output.
- A separate input's debug section references the growing function through an
  undefined function symbol. Both link modes still reject growth; stripping
  debug information permits execution. The original same-input guard test
  remains in place.

Verification: 40 GC tests per memory width and entry point, 163 integration
tests per entry point, 19 Wasm library unit tests, and Clippy with warnings
denied. This does not implement DWARF rewriting within a growing function.

## Follow-up: avoid growth through width-aware segment ordering

The next change assigns low data/element indices to operands in DWARF-protected
inputs when the ordinary order would force those operands to grow. For each
referenced segment, the narrowest retained operand defines its maximum output
index. Stable sorting by that maximum finds a width-preserving assignment when
one exists. Already-feasible input order is unchanged. There is no new option.

Final links reorder runtime segments before assigning IDs. Partial links reorder
data groups and runtime elements and rebuild the data ID map; group-relative
symbol offsets stay unchanged. Segments remain distinct, including equal-content
passive data, and ordinary active-data symbols still relocate correctly.

The previous same-input and external-reference rejection fixtures now link and
execute without changing function bytes. The real Clang DWARF test additionally
combines the compact operand and debug information into one partial input,
then verifies unchanged low/high PCs and line addresses after another direct
or partial link. Its exported function reads an active-data symbol, exercising
data-symbol remapping alongside passive-segment ordering.

A new boundary regression checks both segment kinds: 128 distinct segments
referenced through one-byte operands fit; 129 do not, even after reordering.
The infeasible case still fails explicitly with retained DWARF and executes
successfully with debug information stripped. Thus full DWARF rewriting remains
unimplemented, but links no longer fail when index assignment can avoid it.

Verification: 41 GC tests per width and entry point, 163 integration tests per
entry point, 21 Wasm library unit tests, Clippy, Rust formatting, Python syntax,
and diff checks.

## Follow-up: retained relocations with runtime passive data

Runtime passive data no longer blocks `--emit-relocs`. The retained linking
metadata now emits segment-info records for the passive prefix before the
memory-layout records. In non-shared PIC output, addressable symbols and DATA
relocations refer to the combined memory segment *after* that prefix rather
than incorrectly using segment zero. Passive-only PIC output does not invent
a combined memory segment.

The new `test_retained_runtime_data_metadata` combines 131 literal passive
segments with Clang-generated addressable data and a pointer relocation. It
checks direct/partial inputs, normal/PIC output, compressed/uncompressed code,
and both memory widths. Node executes both the literal-data function and the
addressable-data function. LLVM reads symbols and relocations and parses the
output to YAML; addressable symbols must refer to segments numbered at least
131. Separate passive-only cases exercise the absent memory-layout segment.
The existing GC array-data identity fixture also executes retained output.

Verification: 44 segment/GC tests per memory width and entry point, 163
integration tests per entry point, 21 Wasm library unit tests, Clippy, Rust
formatting, Python syntax, and diff checks.

At this point, retained output with runtime passive **elements** and unavoidable
growth in DWARF-protected inputs remained open. This change does not claim that final output
with retained relocations is interchangeable with a `-r` object.

## Follow-up: retained relocations with runtime passive elements

The passive-element guard is removed after checking the existing output path:
element initializers are rebuilt with final function/global/type indices, while
code relocations and live linking symbols are already retained. No synthetic
`reloc.ELEM` format was introduced. The pinned LLVM 22 `Writer::createRelocSections`
likewise emits relocation sections only for code, data, and custom sections.

Plain `funcref` lists now use the compact passive function-index encoding rather
than expression initializers. This saves exactly two bytes per function entry
and makes those sections readable by LLVM tools. Typed, null, and constructed
initializers retain expression encoding. Unit tests cover remapped multi-byte
function indices and the null-expression fallback.

The core-element regression checks exact element bytes after function-index
rebasing and 130 preceding segments, with and without retained relocations,
direct/partial links, and compressed/uncompressed output. Node checks the
returned function value and the post-`elem.drop` trap. LLVM reads the retained
symbols and CODE relocation records. The fixture leaves four trailing NOPs
because LLVM checks a five-byte relocation field bound even for compressed
operands; this is a reader limitation, not extra padding added by the linker.

The GC fixtures additionally exercise retained output for typed function arrays,
typed nulls, constructed struct elements, and imported/resolved global references,
including shared/shared-memory function-array outputs and repeated partial links.

Verification: 44 segment/GC tests per width and entry point, 163 integration
tests per entry point, 23 Wasm library unit tests, Clippy, formatting, Python
syntax, and diff checks. Unavoidable growth in DWARF-protected inputs remains
unsupported; general drop-in compatibility is not declared complete.

## Follow-up: real DWARF at the unavoidable-growth boundary

`test_unavoidable_growth_with_real_dwarf` replaces the synthetic debug-section
marker with real Clang DWARF 4 in two inputs. One function references 128
distinct passive data segments and the other references one. Each starts with
one-byte segment operands. Fixtures replace inline-assembly NOP runs with
equal-length `data.drop` instructions after a partial link, so the compiler's
original instruction coordinates are unchanged before the tested link.

Both inputs link and execute separately, and LLVM verifies their DWARF. The
small function's low/high-PC range is seven bytes; its first line row through
end-sequence spans six bytes. Combined, 129 distinct indices cannot all fit in
one byte: the small function grows from seven to eight bytes. Its DWARF range
and line-program distances would therefore need rewriting, not merely rebasing
their relocated starting addresses.

Both final and partial links reject that combination and preserve a preexisting
output file. The diagnostic now identifies the input path, input function index,
and old/new body sizes. Stripping debug information produces executable output
with the expected grown operand.

The same two inputs were tested with pinned LLVM 22 in wasm32 and wasm64. Both
reference links report success, but Node rejects their output with `invalid data
segment index: 0` in the padding function. This does not establish reference
support for the input combination or justify dropping bald's guard. LLVM's
driver also explicitly rejects relocation compression with retained debug data.

Decision: retain the guard and treat full DWARF rewriting as a separate
enhancement, not a demonstrated gap against the pinned `wasm-ld` contract. This
does not claim all toolchains or future LLVM releases behave the same way. No
new opt-in mode or partial DWARF transformer was added.

Verification: 45 segment/GC tests per width and entry point, 163 integration
tests per entry point, 23 Wasm library unit tests, Clippy, formatting, Python
syntax, and diff checks.

## Verification

- Both focused methods pass with LLVM 22 as reference.
- The full integration suite passes 163 tests per entry point, including the
  existing DWARF verification and retained-relocation/compression tests.
- All 19 Wasm library unit tests pass; Clippy with warnings denied, Rust
  formatting, Python syntax and diff checks pass.

```sh
RAYON_NUM_THREADS=2 WASM_LD=/tmp/bald-wasm-emsdk/upstream/bin/wasm-ld \
  python3 scripts/test-wasm.py target/ci-test/bald-wasm \
  WasmTests.test_retained_function_offset_signed_addends \
  WasmTests.test_retained_section_offset_negative_addend
RAYON_NUM_THREADS=2 python3 scripts/test-wasm.py target/ci-test/bald-wasm
RAYON_NUM_THREADS=2 BALD_WASM_ARGS=--wasm \
  python3 scripts/test-wasm.py target/ci-test/bald
```
