# Dynamic TLS and partial signature recovery

Shared libraries and PIE executables now support shared-memory TLS in wasm32 and
memory64. Existing static TLS initialization accepts a loader-provided memory
base, keeps allocation templates available, updates local TLS GOT entries, and
applies pointer fixups to each new thread allocation. Exported TLS uses offsets
within the allocation and dylink.0 TLS flags; imported TLS uses the existing GOT
and shared-library interface paths. This includes symbolic binding and dependency
imports. The pointer-store emitter is shared with ordinary PIC relocation fixups.

Atomic startup uses the structured three-state initialization form understood by
Emscripten's passive-segment metadata reader. Ordinary data is initialized once
per loaded memory region, and local GOT initialization still runs per instance.
Shared memory64's default maximum is now 16 GiB, matching
[LLD 18's engine-compatible limit](https://github.com/llvm/llvm-project/blob/release/18.x/lld/wasm/Writer.cpp#L435-L497).
Shared-library memory limits accept an explicit maximum with shared memory.

Partial links now reuse final-link signature recovery: incompatible declarations
against a selected definition warn and become local typed traps. Fatal warnings
preserve prior output. Subsequent links preserve trapping calls, but local trap
addresses become ordinary non-null pointers, matching
[LLD's partial-object stub representation](https://github.com/llvm/llvm-project/blob/release/18.x/lld/wasm/SymbolTable.cpp#L788-L801).

## Validation

- All 106 integration methods pass through standalone and unified entrypoints.
  New cases cover mixed-signature partial objects exchanged with LLD in both
  widths, fatal/suppressed warnings, compression, shared TLS allocation at
  different module bases, aligned BSS, pointer initializers and shared data.
  Existing concurrent-worker startup and static TLS tests also pass.
- All 48 new real Emscripten pthread/dlopen cases pass: two entrypoints, direct
  and partial links, SDK and Bald main executables, ordinary/symbolic/dependency
  variants, and wasm32/memory64-table64. The main thread and two workers retain
  independent TLS values. CI runs the same matrix. MAIN_MODULE=1 retains the
  runtime exports needed when loading TLS libraries into workers.
- All 40 existing Emscripten C, C++, exception, pthread and signature-recovery
  checks pass across both entrypoints and direct/partial modes.
- Seven unit tests, clippy with warnings denied, formatting and diff checks pass.

LLD 18 crashes when compressing the new shared TLS fixture in both widths;
compressed Bald output is tested against expected execution, and uncompressed
LLD remains the differential reference. The pointer-template test explicitly
initializes each thread allocation; LLD's initial static TLS region at a second
module base does not fix up that pointer correctly in this fixture.

## Retired instructions

Five alternating whole-process user-instruction samples per 512-object fixture,
with warm inputs, fresh outputs and Bald output validation included. Runtime
checks run outside measurement. All counters ran at 100%; release hashes match
the measured binary. No elapsed-time claim is made.

| Fixture | Bald instructions | LLD 18 instructions | Bald bytes | LLD bytes |
| --- | ---: | ---: | ---: | ---: |
| Ordinary static | 19,518,111 | 47,367,553 | 7,771 | 7,732 |
| Shared-memory static | 29,553,689 | 54,614,138 | 22,491 | 13,463 |
| Shared-library TLS | 34,906,141 | 56,603,082 | 36,454 | 20,237 |

The ordinary static path is within 0.12% of the preceding 19,495,568 instructions,
with unchanged output size. Segment merging and BSS output-size optimization
remain open; these counters do not imply output-size parity.

Raw reports: [static](dynamic-tls-default-instructions.json),
[shared memory](dynamic-tls-shared-instructions.json),
[shared-library TLS](dynamic-tls-pic-instructions.json).

## Remaining scope

Competing signature definitions, multiple/arbitrary tables, modern GC/reference
objects, additional partial-object forms and advanced metadata remain open.
The tracker no longer treats partial-link GC or `--as-needed` as parity gaps:
both LLD 18.1.3 and the pinned SDK's LLD 22.0.0 reject those options/combinations.
Broader loader and application coverage remains necessary beyond these cases.
