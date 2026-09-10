# Runtime library search milestone

Shared and PIE output now emits `WASM_DYLINK_RUNTIME_PATH` for repeated
`--rpath` / `-rpath` options. Paths retain their order and literal values,
including `$ORIGIN`, colon-separated lists, duplicates, empty strings and UTF-8.
The existing dylink writer and binary string encoder produce the metadata.
Static and partial output have no runtime-path metadata; the test driver forwards
these options to the final PIC link.

`-Bstatic` and `-Bdynamic`, including wasm-ld aliases, select archive-only or
shared-library-first lookup for subsequent `-l` arguments. The parser records
the mode at each library argument and reuses the existing search implementation.
Exact `-l:FILE` names and explicit paths bypass that filename preference.

## Validation

- 86 integration tests pass through both standalone and unified ci-test binaries.
  The selection tests compare with system LLD, covering mode changes, exact
  filenames and failure when archive-only lookup has no archive.
- Runtime-path metadata matches SDK LLD for shared and PIE output, including
  duplicate, empty, UTF-8 and colon-separated values. System LLD 18 lacks rpath.
- 72 Emscripten dynamic-loader workload runs pass across both entrypoints,
  direct/partial links and SDK/bald main executables. Each configuration now
  tests wasm32 and memory64 `$ORIGIN` lookup in a separate virtual filesystem
  directory, and verifies that loading fails without the runtime path.
- Seven unit tests, clippy with warnings denied, formatting and diff checks pass.

The pinned Emscripten 4.0.14 loader uses this filesystem search after runtime
initialization. Startup preloading follows a separate path; this milestone does
not claim runtime-path lookup during preloading. Its previously documented weak
import limitation during recursive dependency loading also remains.

## Instruction counts

Five alternating whole-process retired user-instruction samples, warm native
inputs and fresh outputs; bald validation is included. Runtime execution is
checked outside measurement. The PIC fixture uses 512 objects, one shared
provider and a literal `$ORIGIN/../plugins` runtime path.

| Workload | Bald instructions | LLD instructions | Bald bytes | LLD bytes |
| --- | ---: | ---: | ---: | ---: |
| PIE + provider + runtime path (SDK LLD) | 32,432,951 | 33,081,383 | 20,257 | 20,155 |
| Static baseline (system LLD 18) | 19,347,861 | 47,340,476 | 7,771 | 7,732 |

The rpath case uses the SDK's newer LLD because system LLD 18 does not accept
that option. Bald uses 1.96% fewer instructions in this comparison; this is a
different comparison linker from the preceding milestone. The unchanged static
baseline differs by less than 0.02% from the preceding 19,351,601 instructions,
with unchanged output size. All counters ran at 100%; no wall-clock claim is made.
The benchmark loader now permits newer LLD to omit unused relocation helpers.

Raw samples, tool versions, flags and verified bald binary hashes are in
[runtime-path results](runtime-path-instructions.json) and
[static results](runtime-path-default-instructions.json).

Remaining work includes dynamic TLS, as-needed policies, broader loader coverage
and object-model parity; see [PARITY.md](../../../crates/bald-wasm/PARITY.md).
