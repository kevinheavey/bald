# Bug batch, 2026-10-10

Baseline: `f9ff54338ac9fd8947f0647c1fed8b29731db13f`. The batch adds 95 tests,
compared with 40 in the preceding batch: 84 expose failures before the fixes, and
11 guard valid inputs or the new fast paths.

## Changes

- ELF64 headers: reject unsupported versions, incorrect declared header sizes,
  and overlapping or missing section tables; accept absent section names and
  empty section tables.
- ELF32 and big-endian ELF64 conversion: validate the original header before
  conversion can overwrite its invalid fields. Archive summaries use the same
  checks. Short public conversion calls return errors instead of indexing past
  the input.
- ELF DSOs: reject partial dynamic/symbol/version records and mismatched table
  sizes, validate version-definition records and their string-table links,
  stop metadata at DT_NULL, and exclude hidden, internal and local-version
  definitions from public exports.
- ELF compression and alignment: reject reserved compression-header bits,
  invalid or unrepresentable alignment, compressed NOBITS and missing zstd
  frames; preserve valid zero/unit alignment and empty zlib streams.
- WASM objects: validate standard section order (including tag/data-count
  positions), export names and function indices. The decoder is unchanged;
  an allocation-free framing pass checks order after decoding, and only
  nonempty export lists enter the export validator.
- PE exports: reject empty/NUL-containing strings and duplicate public names,
  and write zero functions for an empty table. The two private export-plan
  tables share immutable names, saving one allocation per named export.
- Script matching: support all twelve ASCII POSIX classes, escapes and literal
  unmatched bracket openers; keep escaped patterns visible to the section
  index. Version scripts, dynamic lists, section and file descriptions keep
  punctuation inside bracket expressions. Unmatched bracket runs scan once.

## Validation

The main linker's full integration matrix passed, including native LTO,
MinGW/Wine execution, cross-architecture and relink-fuzz checks. An old cache
fixture with zero ELF version/header-size fields was corrected after that run.
All workspace library tests and the remaining workspace tests/doctests passed.
The affected ELF script/shared/version suites and PE/WASM integration suites
were rerun after their final changes. All 95 added tests pass.

Commands used for coverage (the full workspace run reached the cache fixture
failure after the main integration matrix; the partitioned runs completed it):

```sh
cargo test --workspace --locked
cargo test --workspace --locked --lib
cargo test --workspace --locked --exclude bald
cargo test --locked -p bald --doc
cargo test --locked -p bald --test elf_linker_scripts --test elf_linker_script_semantics --test elf_symbols_versions --test elf_shared
cargo test --locked -p bald --test wasm_fast_relink --test wasm_relink_fuzz --test pe_exports --test pe
cargo test --locked -p bald-wasm
cargo test --locked -p bald-wasm-parse -p bald-pe-export
cargo clippy --workspace --locked --all-targets --no-deps -- -D warnings
cargo fmt --all -- --check
uv run --managed-python --python 3.13 python scripts/check-crate-size.py
uv run --managed-python --python 3.13 python scripts/check-wildcard-imports.py
```

All 599 first-party crates remain within the 1,000-line limit. The workspace
lint inheritance and `pub_use`/wildcard prohibitions remain enforced.

## Performance regression gate

This is a synthetic before/after gate, **not the canonical scorecard** and not
an all-program performance claim. Both binaries were built with
`scripts/build-release.sh -p bald`, with the baseline copied before source edits.
The final measured source is `a590d1f9f6122c3b496c740be7aac9168df6bb64`.

Ten workloads use 500 objects and eight additional functions per object, with
native ELF compressed DWARF, ELF32, s390x, WASM, Mach-O, PE, native DSO scanning,
version scripts, lazy archives and ordinary bracket patterns. Native shared
libraries are loaded and called; WASM is checked by wasmparser; other targets
are structurally checked by LLVM, including the complete PE/Mach-O function
export set. Cross-target outputs are not executed.

Inputs are warm, outputs fresh on ext4, BALD_CACHE=0, and both arms use their
backend's default fork mode. Each workload has 240 balanced rounds (AB then
BA), after four warmup pairs. Compiler-interference preparation is identical
before **every arm**. Each pair must have byte-identical output; traced regular
input files are hashed before/after the gate. Timings use the repository's
pre-exec release boundary and drain descendants before another sample.

Ratios are geometric means of paired before/after wall times. Intervals use
Student-t bounds on balanced log ratios; >1 is faster after the fixes. The
1% practical margin applies. Inconclusive intervals are not parity or wins.

| Workload | Before/after | 95% interval | Verdict |
| --- | ---: | --- | --- |
| elf | 0.9955 | 0.9861–1.0049 | inconclusive |
| elf32 | 1.0171 | 1.0074–1.0269 | inconclusive |
| be64 | 1.0033 | 0.9933–1.0134 | inconclusive |
| wasm | 0.9881 | 0.9683–1.0084 | inconclusive |
| macho | 1.0004 | 0.9921–1.0089 | parity |
| pe | 1.0036 | 0.9799–1.0279 | inconclusive |
| elf-dso | 1.0052 | 0.9938–1.0166 | inconclusive |
| elf-version-script | 0.9986 | 0.9898–1.0076 | inconclusive |
| elf-archive | 1.0022 | 0.9939–1.0107 | inconclusive |
| elf-class-patterns | 1.0020 | 0.9932–1.0109 | inconclusive |

No workload has a statistically confirmed slowdown at the 1% margin. Only
Mach-O establishes parity; the nine inconclusive intervals do not rule out
small regressions. WASM has the lowest point estimate (0.9881, about 1.2%
slower), with a confidence interval spanning slowdown and speedup.

The captured [measurement script](measure.py), [workload commands](workloads.json)
and [WASM validator](wasm-validator.rs) retain the paths used on this host.
They require the generated corpus and saved baseline binary; input hashes
record their identities, rather than bundling binaries or build products.

Raw final samples/provenance are in [timings.json](timings.json), with resolved
input identities in [inputs.json](inputs.json). Earlier `initial-*`,
`pre-hot-loop-*`, `hot-loop-*`, `pre-decoder-isolation-*` and
`asymmetric-preparation-*` files are development diagnostics, not final
performance evidence: their compiler check ran before AB pairs but not BA
pairs, creating asymmetric preparation. Their apparent PE/WASM slowdowns
prompted the hot-path and allocation changes above. A focused run, an old-code
control and identical-binary controls exposed timing noise and the preparation
asymmetry. Do not combine these provisional samples with the final gate.
