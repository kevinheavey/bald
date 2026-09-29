# Linker validation boundary audit

Bald base `da8ab327`; production release `bald-wasm`; reference LLD 22.0.0,
commit `1cc84bcc08f723a6ba9d845c3fed1777547f45f9` from the retained Emscripten SDK.
Binary hashes, exact commands and diagnostics are in [results.json](results.json).
The governing analysis is [VALIDATION.md](../../../../crates/bald-wasm/VALIDATION.md).

The runner generates 69 fixtures: 57 object-contract cases (including two valid
controls) and 12 malformed-function cases across wasm32/wasm64. It runs each
through Bald's object parser, Bald's final linker, and LLD: 207 invocations.
This is diagnostic evidence, not a requirement to mimic LLD on invalid input.

| Cases | Bald parser | Bald linker | LLD |
| --- | --- | --- | --- |
| 2 valid controls | accepts | accepts | accepts |
| 12 malformed functions | accepts | rejects in final validation | accepts |
| 54 other malformed metadata/object cases | rejects | rejects | mixed |
| 1 computed relocation overflow (wasm64 object, 32-bit relocation) | accepts | rejects during relocation | accepts |

The six function mutations are stack underflow, wrong result type, invalid local
index, invalid branch depth, unknown opcode and missing function end. Node
`WebAssembly.validate` rejects all six wasm32 LLD outputs; it accepts the valid
wasm32 control. No runtime validation assertion is made for memory64 here.

For the 54 malformed-object cases, LLD rejects 30 normally, terminates by signal
on 16, and accepts eight. Accepted cases are symbol UTF-8, alignment, unpadded
relocation and overlapping-relocation fixtures in both widths. The out-of-memory
terminations occur under the runner's 2 GiB address-space limit. Bald rejects all
54 through its input parser, without relying on output validation. It preserves
existing output on every failed link in the audit.

These counts do not establish universal required rejection policies for malformed
inputs. Keep safe accesses and correct relocation/link semantics; distinguish
explicit ABI requirements from optional stronger diagnostics. A full Wasm
validator cannot replace linking-metadata checks.

Reproduce on Linux (Cargo, Node, working Bald and wasm-ld binaries required):

```sh
python3 scripts/audit-wasm-validation.py \
  --directory /tmp/new-wasm-validation-audit \
  --linker target/release/bald-wasm \
  --reference /tmp/bald-wasm-emsdk/upstream/bin/wasm-ld
```

The directory must be new. The runner builds a small parser probe against the
current checkout. Fixtures reuse `test-wasm-malformed.py`; versions of that
script and the parser therefore matter when reproducing. LLD's symlink name
must be preserved because its generic driver selects a format using argv[0].
Runtime probes validate but do not execute malformed Wasm. Each probe has a
30-second wall limit, five CPU seconds, a 2 GiB address-space cap and no core dumps.

Seven existing integration tests also pass: target-feature policy, duplicate and
signature errors, signature-mismatch trap stubs, shared-interface mismatches,
recursive type identity, missing type relocations, and invalid recursive/type
references. These confirm important checks that must survive the migration;
they currently run with full validation still enabled.

## Implementation checks (2026-09-18)

25 Rust contract tests, five link-contract
tests, 46 GC tests per memory width, 2,694 malformed-input cases, and Emscripten
partial/shared-library runtime tests passed. The 186-test integration run had nine
skips and one transient executable-not-found error during a concurrent rebuild;
that WASI test passed when rerun after the build. A 31-second fuzz smoke test
completed 216,916 executions without a failure. Strict Clippy, the Windows cross
check, the fuzz workspace check, and the 342-crate size check passed.
