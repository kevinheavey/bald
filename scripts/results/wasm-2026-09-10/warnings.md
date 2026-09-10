# Unresolved-symbol warning milestone

`--warn-unresolved-symbols` now reports unresolved function/data references and
uses the existing fallback machinery: functions trap and data addresses resolve
to zero. `--error-unresolved-symbols` restores errors. Ignored symbols, dynamic
imports, allowed imports, weak undefined symbols and discarded references do not
produce these unresolved-symbol warnings.

The backend reuses `bald-args-diagnostics` for warning display, suppression and
counting. `--fatal-warnings` now fails before atomic output publication;
`--no-fatal-warnings` reverses it. `--no-warnings` / `-w` uses bald's shared
suppression policy. Each unresolved symbol is reported once with a referring
object. Diagnostics are per link, without persistent warning state.

The last warn/error selector wins. `ignore-all` and `import-dynamic` select their
own behavior; legacy `--allow-undefined` overrides unresolved policy regardless
of argument order, following
[LLD's policy selection](https://github.com/llvm/llvm-project/blob/release/18.x/lld/wasm/Driver.cpp).

## Validation

- 94 integration tests pass through both standalone and unified ci-test binaries.
  New differential tests check warning/error precedence, fatal warning output
  preservation, trap/zero behavior, imports, weak symbols, dead references and
  allow lists. Additional cases cover native/full-LTO/ThinLTO, partial links,
  memory64 and suppression. The LLD 18 dynamic-import fixture opts into its
  experimental PIC feature to suppress an unrelated stability warning.
- All 48 existing C WASI, Rust and Emscripten workload runs pass: both entrypoints,
  directly and through partial linking, including Emscripten memory64 and pthreads.
- Seven backend unit tests pass; clippy with warnings denied, formatting and diff
  checks pass. The shared diagnostics crate is also included in the cargo test run.

Unresolved globals/tags without an import policy still fail. System LLD 18 can
emit an invalid global index for an unresolved global in warning mode; bald keeps
its output-validity requirement. Signature-mismatch recovery remains separate
work, along with the other gaps in [PARITY.md](../../../crates/bald-wasm/PARITY.md).

## Retired instructions

Five alternating whole-process user-instruction samples for the unchanged
512-object static fixture, with warm native inputs and fresh output. Bald output
validation is included; runtime validation is outside measurement.

| Linker | Median instructions | Output bytes |
| --- | ---: | ---: |
| Bald | 19,351,823 | 7,771 |
| System LLD 18 | 47,429,048 | 7,732 |

The bald count is within 0.01% of the preceding 19,350,652 instructions, with
identical output size. All counters ran at 100%. This checks the ordinary link
path; it does not measure warning-output cost or establish elapsed-time speedups.
Raw samples, flags, tool versions and the verified release hash are in
[the instruction results](warning-default-instructions.json).
