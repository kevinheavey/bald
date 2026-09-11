# Malformed Wasm and archive inputs

All 4,041 corpus invocations completed: 1,347 per tool, including 2,694 through
bald and 1,347 reference invocations. The corpus passes for both bald entry
points, with no crashes,
hangs, missing diagnostics or failed-link output changes observed. It covers
native wasm32 and memory64 objects, final and relocatable output, and archives.

## Defect fixed

The shared archive reader treated any incomplete member header as EOF. An
archive consisting of its magic followed by a partial header was accepted as
empty, and the successful link replaced an existing output. LLD rejected the
same archive. Bald now distinguishes EOF from remaining header bytes and reports
the archive path and byte offset when a header is truncated. This also applies
to the shared reader used by the ELF linker.

The established tolerance for an omitted final alignment byte is retained;
empty regular/thin archives remain accepted. Tests cover all 59 incomplete
header lengths for both regular and thin archives, and an incomplete header
after an otherwise valid member. The standalone integration regression checks
both linkers' rejection and prior-output preservation.

Native-object parsing diagnostics now identify the direct object, whole-archive
member, lazy input or selected archive member involved. Error context is formed
only on failure. A dedicated regression checks the filename and output
preservation; the corpus additionally checks filenames for malformed symbol and
relocation indexes.

## Corpus and oracle

`test-wasm-malformed.py` constructs small Wasm objects and archive containers.
It includes malformed LEB lengths, duplicate sections, invalid linking versions,
huge symbol counts, symbol indexes/ranges/kinds, invalid UTF-8, constructors,
alignments, relocation sections/symbols/types/offsets, overlapping relocations,
truncated addends, damaged archive headers/bodies/names, and missing thin members.
Each width also gets 256 seeded byte-mutation inputs and every prefix of the
base object. All inputs remain in the selected directory for reproduction.

Structured cases have explicit bald acceptance/rejection expectations. Mutation
and truncation inputs can remain valid, so those rows check process robustness,
diagnostics and atomic failure without assuming every byte change is invalid.
Successful links must produce a Wasm header; the runner does not fully validate
arbitrary mutated instruction streams.

Relocation value overflow has a separate phase-aware check: a memory64 object
uses a 32-bit address relocation against an absolute value above 4 GiB. Bald
rejects the final link. A partial link may retain the unresolved relocation;
linking that partial output must still reject the overflow and preserve the
old destination. Treating the partial link itself as invalid would be an
incorrect test oracle.

Each command runs with a 10-second wall timeout, 5-second CPU limit and 2 GiB
address-space limit, with core dumps disabled. The sentinel output is reset
before each invocation. Nonzero exits must leave it byte-for-byte unchanged.
Signals, panic/abort markers and timeouts are failures for bald. These limits
bound the test processes; they are not new production linker resource limits.

```
python3 scripts/test-wasm-malformed.py \
  --linker target/release/bald-wasm --linker target/release/bald \
  --reference /usr/bin/wasm-ld-18 \
  --directory /tmp/bald-malformed-final-validation
RAYON_NUM_THREADS=2 python3 scripts/test-wasm.py target/release/bald-wasm
RAYON_NUM_THREADS=2 BALD_WASM_ARGS=--wasm \
  python3 scripts/test-wasm.py target/release/bald
```

## Reference behavior and validation bounds

LLVM 18 outcomes are recorded independently and cannot excuse a bald crash or
failed-link output change. LLVM's reader aborts on some malformed LEB/count
encodings. It accepts some inputs bald rejects, including overlapping relocation
fields, and rejects some bald acceptance controls: no-input links involving
empty archives and the existing omitted-final-padding tolerance. The evidence
separates these policy differences from crashes. Representative inputs were
also observed with the pinned SDK 33 LLD 22.1.0; their outcomes are included.

This native-object corpus does not fuzz LLVM bitcode, prove all instruction
streams valid, or establish exhaustive memory-safety coverage. Native Windows
and macOS execution is not covered by this Linux run.

Both entry points pass all 153 integration regressions with no skips. Shared
archive/ar and Wasm unit tests, clippy, formatting, Python compilation and diff
checks pass. Eight targeted ELF checks cover empty regular/thin archives and
truncated headers through the shared reader. No performance or hosted-workflow
run was made.

[Machine-readable summary](malformed-inputs.json) records tool/source hashes,
counts, output-preservation results, reference observations, ELF checks and
validation logs. The full per-invocation record is retained at
`/tmp/bald-malformed-final-validation/results.json`, alongside every corpus input.
