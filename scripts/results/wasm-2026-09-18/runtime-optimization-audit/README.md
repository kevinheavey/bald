# Runtime optimization audit

Historical findings, now addressed by [the implementation and regressions](../runtime-optimization-fixes/README.md).
The reproduction script targets the audited commit below.

Audited commit `9004b2df`; LLVM 18.1.3, Linux host, x64 COFF and wasm32 outputs.
This audit changes no compiler/linker behavior. Four optimization losses were
confirmed; the first two affect the native helper itself, not just legacy paths.

## 1. Ordinary COMDATs are unnecessarily treated as redefined

`crates/bald-llvm-lto/worker/native.h:69-77` sets `LinkerRedefined` for every weak,
common or COMDAT symbol and ordinarily leaves `FinalDefinitionInLinkageUnit`
false. Only groups passing through the new section-selection path get more
precise flags. These policies are shared by PE and Mach-O, despite different
runtime binding rules.

Reproduction: two identical `weak_odr` COMDAT functions returning 41, plus a
third input calling the function and adding 1. There are no native competitors.
Full LTO with `any` produces a stack adjustment, call, increment and return
(16 bytes for the caller); changing only the group kind to `largest` reaches the
new selection path and produces `mov eax,42; ret` (6 bytes). The ThinLTO control
folds both kinds: do not generalize the observed loss to every ThinLTO case.

This confirms a missed optimization for ordinary COFF full-LTO COMDATs. The
correct repair is precise per-symbol binding information; it must preserve actual
Mach-O dynamic weak interposition and real native competitors. Do not globally
clear the flags. LLVM documents their separate meanings in
[SymbolResolution](https://www.llvm.org/docs/doxygen/structllvm_1_1lto_1_1SymbolResolution.html).

## 2. Native helper marks all definitions externally visible

The same function unconditionally sets `VisibleToRegularObj = true`. This prevents
LLVM from treating IR-only helpers as internal and specializing them. The PE
legacy path also preserves all public definitions. Archive extraction and exports
need accurate roots, not an assumption that every symbol can have external callers.

Reproduction: `noinline int secret(int x) { return x*x; }` and exported
`answer() { return secret(7); }`, compiled with full LTO. Only `answer` is exported,
with no native inputs. Bald retains an argument setup/jump and the multiplication
in `secret`; LLD 18 reduces `answer` to `mov eax,49; ret`. The `noinline` attribute
prevents ordinary inlining from concealing the specialization opportunity.

Repair: pass real native references, exports, entry roots and retention directives
into the helper. Preserve correctness across runtime-library/archive extraction
by recomputing when the selected set changes. Keep final-definition information
separate from external visibility.

## 3. Missing native helper still causes per-input LTO isolation

`crates/bald-llvm-lto/src/mixed.rs:37-61` compiles each module separately when
full/Thin inputs share definitions. Discovery in `src/native.rs` still permits
this fallback for non-COMDAT shared symbols when no suitable helper is found.
An automatically discovered but unloadable helper can also take this path.

Re-ran `native_lto_worker` successfully. Its regression explicitly compares
machine-code call counts: the fallback has more calls than the helper path.
It also invalidates an installed helper and verifies the return to the less
optimized output. This covers Mach-O arm64 and COFF arm64/x64 output generation.
Thus this is reachable, tested behavior, not merely dead compatibility code.

Repair: use the resolution-capable helper for these links; do not silently change
the optimization model based on helper availability.

## 4. Legacy Wasm wrapping disables unrelated IR optimization

`crates/bald-wasm-lto/src/lto.rs:294-300,437-444` permits a missing helper for
`--wrap` and calls `Session::compile_interposable`. The legacy full-LTO path uses
`codegen_only`, skipping IR optimization for the entire input set; the all-Thin
path also receives the codegen-only setting.

Reproduced full LTO with `--wrap=target` and an unrelated `answer()` calling
`calc()` returning 42. Without the helper, Wasm retains both functions and the
call. With the helper, `answer` directly returns 42. This fallback is reachable
using a bare libLTO configuration; packaged backends already choose the helper.

Repair: apply per-symbol wrapping resolutions through the helper, rather than
turning off IR optimization globally.

## Scope and intentional constraints

Also inspected ELF plugin symbol resolutions, LTO optimization defaults, native
archive handling, relaxation guards and build profiles. ELF already distinguishes
IR-only definitions from real externally needed roots. No corresponding blanket
IR-optimization disable was found there in this review. Dynamic interposition,
partial-link retention and address-significance constraints must remain correct;
they are not automatically bugs. Production ThinLTO for Bald itself is the
previously accepted build-time choice; the reduced `ci-test` profile is deliberate.
This is a focused policy audit, not a claim that every runtime optimization in
all formats has been exhaustively measured.

## Reproduction

Build the current helper with `scripts/build-lto-worker.py`, then:

```sh
python3 scripts/results/wasm-2026-09-18/runtime-optimization-audit/reproduce.py \
  --bald target/release/bald --wasm target/release/bald-wasm \
  --helper /path/to/libbald-lto.so --llvm-bin /usr/lib/llvm-18/bin \
  --wasm-dis /path/to/wasm-dis --output /tmp/bald-runtime-audit
BALD_TEST_LTO_WORKER=/path/to/libbald-lto.so \
  cargo test -p bald --test native_lto_worker
```

The script emits inputs, outputs and disassembly/WAT for findings 1, 2 and 4.
It requires Linux LLVM tools with x64 COFF and WebAssembly targets. The helper
must match libLTO; the legacy-copy directory and LLVM search directories must
not contain another discoverable helper/backend when checking the Wasm fallback.
