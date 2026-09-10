# Function signature recovery milestone

The final linker now warns when an undefined function declaration disagrees with
the selected definition and replaces that declaration's resolution with a local
trap function of the declared type. Correctly typed callers and the definition
remain usable. The local function uses the existing type, GC, table, GOT,
relocation, compression and code emission paths, and shares its trap body with
unresolved-symbol stubs. Fatal/suppressed warnings use the existing diagnostics.

Static function-pointer relocations to signature stubs use zero, matching LLD 18;
PIC relocation handling retains module-relative table-base semantics. The output
now also retains a declared table when indirect calls remain but no non-stub
function needs a table slot. This avoids invalid output for indirect trap calls.
The recovery follows the selected-definition case in
[LLD's signature variants](https://github.com/llvm/llvm-project/blob/release/18.x/lld/wasm/SymbolTable.cpp).

## Validation

- 98 integration tests pass through both standalone and unified ci-test binaries.
  Differential cases preserve valid callers while checking direct/indirect traps,
  multiple incorrect signatures, static pointer values, debug inputs, compression,
  shared output, memory64, import-only errors and fatal-warning output preservation.
  Mixed native/full-LTO/ThinLTO inputs and separately produced partial objects pass.
- All 52 C WASI, Rust and Emscripten workload checks pass across both entrypoints.
  This includes the 48 existing direct/partial workloads and four new direct
  Emscripten signature-recovery cases, in wasm32 and memory64. Each new program
  returns 42 through the valid call path and traps when the mismatched call runs.
  Existing CI Emscripten invocations include the new cases automatically.
- Seven unit tests, clippy with warnings denied, formatting and diff checks pass.

Competing definitions with different signatures, ambiguous import-only signatures,
shared-library interface mismatches and mixed-signature partial output still fail.
The new recovery applies to mismatched declarations against a selected native/LTO
definition at the final link. Further variant/object-format coverage and dynamic
TLS remain in [PARITY.md](../../../crates/bald-wasm/PARITY.md).

## Retired instructions

Five alternating whole-process user-instruction samples for the unchanged
512-object static fixture. Inputs are warm and outputs fresh; bald validation is
included, and runtime verification is outside measurement.

| Linker | Median instructions | Output bytes |
| --- | ---: | ---: |
| Bald | 19,360,142 | 7,771 |
| System LLD 18 | 47,360,439 | 7,732 |

Bald remains within 0.05% of the preceding 19,351,823 instructions, with unchanged
output size. All counters ran at 100%. This measures the ordinary link path,
not warning/stub-generation cost, and makes no elapsed-time claim.
Raw samples, flags, versions and the verified release hash are in
[the instruction results](signature-default-instructions.json).
