# Retained relocation and debug-mode audit

Starting baseline: `c12e37a5`. This pass continues the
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

Segment-index growth with retained DWARF is still an open limitation. Removing
the guard requires correct updates to debug ranges and line programs, not just
relocation offsets. This pass does not claim that those debug transformations
or all core-object forms have been implemented.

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
