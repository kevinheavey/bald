# wasm-ld drop-in compatibility audit: driver and partial-object pass

Starting baseline: `c381a3ae`. Application acceptance is not sufficient to claim
drop-in compatibility. This pass compares the actual LLVM option definitions
and driver rules with bald, then tests discrepancies rather than relying on
matching option names.

Reference: Emscripten 4.0.14's LLD 22, LLVM revision
`1cc84bcc08f723a6ba9d845c3fed1777547f45f9`, specifically
`lld/wasm/Options.td`, `lld/wasm/Driver.cpp`,
`llvm/include/llvm/BinaryFormat/WasmRelocs.def`, and the memory-limit reader in
`llvm/lib/Object/WasmObjectFile.cpp`. The ordinary regression suite also uses
system LLVM 18. Newer reference options are tested against LLVM 22 explicitly.

## Confirmed gaps repaired

| Area | Mismatch before this pass | Regression |
|---|---|---|
| Option spellings | Rejected GNU single-dash spellings, joined short arguments, separated `-O`, `-E`, `-V`, long library/path aliases, `--mllvm`, and `--no-pie` | `test_lld_option_spellings` |
| Memory options | An import could erase an explicit export; unnamed flags could overwrite named settings; shared output discarded a requested import name and silently accepted an incompatible export | `test_memory_option_precedence` |
| Shared defaults | `--shared` could override an earlier `--no-export-dynamic` | `test_shared_export_and_partial_gc_option_precedence` |
| Partial defaults | `-r` could override an earlier explicit `--gc-sections` instead of rejecting the combination | Same test |
| Response files | Single-dash and separated quoting options were accepted too late to affect response expansion | `test_response_quoting_spellings` |
| Explicit entry | An entry specified before `-r` was silently discarded; shared output discarded explicit entries | `test_explicit_entry_with_shared_and_partial` |
| Warning policy | Unknown `-z` values were hard errors instead of warnings subject to fatal-warning policy | `test_unknown_z_option_warning_policy` |
| Partial layout | Rejected valid layout/import options which LLD accepts under `-r`; an earlier bald-only test incorrectly required two of those rejections | `test_partial_ignores_final_memory_layout_options` |
| Partial memory encoding | Rejected LLVM 22 partial objects carrying custom page-size limits, including memory imports | Same test, LLVM 22 reference |

All seven new test methods are in `scripts/test-wasm.py`. The partial-object
test covers both memory widths and both producer/consumer directions. It does
not merely check that the partial-link command exits successfully: each output
must survive a final link and execute correctly. Memory page-size exponents are
bounds-checked when consumed; final layout is selected at final link time.

Named memory options take precedence over unnamed forms as in LLVM, while
explicit boolean options override mode-dependent defaults. GNU normalization
uses an explicit allowlist rather than accepting every Wasm option with one
dash. No new opt-in or speculative proposal implementation was introduced.

## Coverage inventory and limits

| Contract | Evidence available | What this does not establish |
|---|---|---|
| Advertised option catalogue | All 100 LLVM 18 and 109 LLVM 22 help spellings have parser entries after this pass; source definitions were also inspected for hidden aliases | Name coverage is not proof of every argument value or combination |
| Archives and resolution | Existing tests cover ordinary/thin/BSD archives, lazy libraries, COMDAT, weak/strong resolution, wrapping and cross-linker partial chains | All possible symbol-resolution combinations remain outside a finite corpus |
| Relocations | The pinned LLVM relocation catalogue contains IDs 0–26; bald's reader recognizes that range, with width/type/offset checks and existing relocation tests | An accepted relocation ID is not proof of every relocation/section/output-mode interaction |
| LTO | Existing native/full/ThinLTO and distributed-index tests, plus real-toolchain/application acceptance | This pass does not re-establish every backend-version pairing |
| Runtime ABI | Existing Emscripten dynamic-linking, startup, TLS/pthread, memory64, and C/Rust runtime tests | Host JS APIs are not linker features; their presence is not a linker compatibility claim |
| GC/typed references | Existing core-GC object and partial-link tests | Proposal types previously removed remain outside this claim; every legal core-object form has not been audited here |
| Debug/custom metadata | DWARF, compression, custom-section and retained-relocation tests, including runtime passive segments | Unavoidable growth with retained DWARF remains guarded; the pinned reference does not produce valid output for the audited combination |

The last column is intentional: this is a completed driver/partial-object audit
pass, **not a claim that drop-in compatibility is finished**. Follow-up passes
examine object/relocation/debug-mode guards using valid inputs to distinguish
actual gaps from unsupported upstream formats. Size-default changes still need
measurement against real applications and compatibility checks.

The [retained-relocation follow-up](retained-relocation-audit.md) repairs two
signed-addend failures, enables retained output for passive data/elements, and
records real-DWARF/reference evidence for unavoidable segment growth. Full DWARF
rewriting remains a separate enhancement, rather than a demonstrated missing
pinned-reference feature. These guard investigations no longer need to block
the next size-focused pass; they do not establish universal compatibility.

## Verification

Final results: 161 integration tests passed per entry point; all seven focused
methods passed with LLVM 22; 19 Wasm and six response-parser unit tests passed;
Clippy and formatting/diff checks passed. Four Emscripten main-linker harness
invocations (two entry points, direct/partial) passed 48 runtime checks across
both widths.

The malformed/control corpus completed 4,041 invocations: 1,347 per bald entry
point and 1,347 reference observations. There were zero bald failures under its
explicit validity, crash, timeout and output-preservation checks. The 219
reference observations are tracked independently by that harness, not counted
as bald regressions or evidence of full compatibility on valid inputs. Full
records remain in `/tmp/bald-cli-audit-malformed/results.json`.

The seven focused methods are run explicitly with
`WASM_LD=/tmp/bald-wasm-emsdk/upstream/bin/wasm-ld`. The full base suite uses
LLVM 18 with both entry points (`BALD_WASM_ARGS=--wasm` for unified bald).
Response parsing is shared infrastructure, so its unit suite is included with
the Wasm library units. Emscripten main-module dynamic links, including direct
and partial links, are checked with both entry points and both memory widths.

Reproduction commands for the main checks:

```sh
RAYON_NUM_THREADS=2 python3 scripts/test-wasm.py target/ci-test/bald-wasm
RAYON_NUM_THREADS=2 BALD_WASM_ARGS=--wasm \
  python3 scripts/test-wasm.py target/ci-test/bald
cargo test --profile ci-test -p bald-wasm --lib -p bald-response
cargo clippy --profile ci-test -p bald-wasm -p bald-response -p bald -- -D warnings
```
