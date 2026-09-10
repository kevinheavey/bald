# Symbolic binding milestone

`-Bsymbolic` / `--Bsymbolic` binds shared-module definitions locally while leaving
undefined symbols imported. This reuses the existing local GOT, instantiation
initializers and data relocation machinery used by PIE. Native, full-LTO,
ThinLTO and partial-link inputs use the same final binding decision.

The change also preserves live public weak exports with `--no-export-dynamic`,
including when symbolic binding eliminates the GOT import that previously forced
an export. Hidden weak definitions remain hidden; unused weak definitions can be
garbage-collected. This follows LLVM's
[weak symbol export policy](https://github.com/llvm/llvm-project/blob/main/lld/wasm/Symbols.cpp).

## Validation

- 89 integration tests pass through both standalone and unified ci-test entrypoints.
  Differential cases cover data and function pointers, unresolved imports,
  full/ThinLTO, partial links, compression, weak definitions, memory64, export
  visibility and garbage collection.
- 88 labeled Emscripten loader cases pass across both entrypoints, direct/partial
  links, SDK/bald main executables, and wasm32/memory64. Each new symbolic case
  runs twice: ordinary shared output uses conflicting host definitions and
  returns 121; symbolic output uses its own definitions and returns 42 while
  still importing an external data symbol.
- Seven unit tests, clippy with warnings denied, formatting and diff checks pass.
  The existing CI loader matrix includes the new cases automatically.

## Retired instructions

Five alternating whole-process user-instruction samples with warm native inputs,
fresh output and bald's validation included. Runtime validation is outside the
measurement. The symbolic fixture has 512 PIC objects compiled with default
visibility, links with `-Bsymbolic --no-export-dynamic`, and exercises local GOT
initialization for the live data accesses. This is a different fixture from the
preceding runtime-path benchmark, which used hidden visibility and SDK LLD.

| Workload | Bald instructions | System LLD 18 instructions | Bald bytes | LLD bytes |
| --- | ---: | ---: | ---: | ---: |
| Symbolic shared library, 512 objects | 31,227,992 | 55,154,624 | 24,159 | 24,086 |
| Static baseline, 512 objects | 19,350,652 | 47,436,989 | 7,771 | 7,732 |

Bald uses 43.38% fewer instructions for this symbolic fixture, with 73 additional
output bytes. The unchanged static fixture is within 0.02% of the previous
19,347,861 instructions, with identical output size. All counters ran at 100%.
These results do not establish elapsed-time speedups.

Raw samples, flags, tool versions and verified release hashes are in
[symbolic results](symbolic-instructions.json) and
[static results](symbolic-default-instructions.json).

Dynamic TLS, additional symbol policies, broader loader coverage and object-model
work remain tracked in [PARITY.md](../../../crates/bald-wasm/PARITY.md).
