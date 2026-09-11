# WebAssembly performance backlog results

Baseline: `b675c23b` (`bald-wasm-export-roots`). Accepted implementation: `53b7188a`, on `codex/wasm-linker`.
The complete item-by-item disposition is in [the backlog](../../../WASM-PERFORMANCE-BACKLOG.md).
All counters are user-mode instructions including descendants. Inputs are warm,
outputs are fresh, and compilation/runtime checks occur outside measurements.
Instruction counts, elapsed time, and peak RSS are measured separately; samples
alternate linker order. Native comparisons use seven samples and seven RSS runs,
pinned to CPUs 0–1 with two workers. LTO comparisons use five of each. Parallel
experiments use CPUs 0–7 and explicitly sweep 1/2/4/8 workers.

## Accepted work

The implementation shares timing, ragged storage, segment lookup and resolution
memoization while keeping Wasm final/partial resolution rules local. It removes
repeated initializer/direct-call/COMDAT scans, repeated segment metadata searches,
lookup-only string clones and copies of pooled payloads. Mostly-dead inputs pay
approximately 1.5 MiB more peak memory (~4%), while partial links use about 4.5 MiB
less. Inactive LTO objects receive no resolution-cache entries.

The targeted synthetic cases are intentionally pathological; their large gains
must not be advertised as general SDK gains. The Rust fixture uses the actual
Rust standard-library archive graph, formatting, BTreeMap, allocation and sorting.
C/C++ generated fixtures cover density and grouping extremes. Shared and memory64
corpus measurements check identical bytes; their runtime behavior is covered by
the separate regression and SDK suites.

## Measured accepted build

The accepted binary and input hashes are in [backlog-verified-corpus.json](backlog-verified-corpus.json).
Every native corpus case matches the baseline output bytes. Map text also matches
for the unmerged-segment case. Runtime checks cover ordinary, partial→final,
initializer, signature, COMDAT and Rust fixtures.

| Case | Instructions, millions: before → after | Reduction | Peak RSS, KiB: before → after |
| --- | ---: | ---: | ---: |
| dense | 349.80 → 346.34 | 1.0% | 26876 → 27648 |
| mostly-dead | 350.36 → 350.68 | -0.1% | 39144 → 40632 |
| many-small | 181.32 → 179.97 | 0.7% | 16028 → 16056 |
| debug | 540.27 → 508.57 | 5.9% | 39108 → 39884 |
| memory64 | 351.16 → 347.71 | 1.0% | 27640 → 27648 |
| partial | 592.00 → 484.05 | 18.2% | 37624 → 33028 |
| shared | 398.88 → 380.89 | 4.5% | 27644 → 27652 |
| rust | 116.29 → 105.25 | 9.5% | 25796 → 26568 |
| initializers | 206.09 → 79.40 | 61.5% | 10700 → 11476 |
| unmerged-map | 688.42 → 6.25 | 99.1% | 5328 → 5328 |
| comdat-partial | 265.25 → 116.61 | 56.0% | 13004 → 13008 |
| signature-mismatches | 331.78 → 90.67 | 72.7% | 11468 → 12244 |

The accepted [SDK measurements](backlog-verified-sdk.json) use identical SDK inputs
for bald and LLD. Bald uses about 2% fewer instructions than the starting build;
output size is unchanged. The exception case still exceeds LLD's instruction count
and size for the retention-policy reasons discussed below.

| SDK case | Instructions, millions: bald / LLD | Median ms: bald / LLD | Bytes: bald / LLD |
| --- | ---: | ---: | ---: |
| cpp | 227.52 / 280.21 | 30.90 / 42.59 | 409,236 / 408,030 |
| exceptions | 330.43 / 301.46 | 42.93 / 46.33 | 902,763 / 730,597 |

## Decisions not to ship

The parallel prototype is preserved in [experiments/parallel.patch](experiments/parallel.patch)
with its [measurement driver](experiments/parallel.py). Apply the patch to the
serial source shape used during the experiment and add `rayon.workspace = true`
to `crates/bald-wasm/Cargo.toml`; build the standalone release binary. It is an
experimental harness for captured native inputs, not a production ingestion path.
The parsing experiment preserves object order but does not implement the complete
mixed-input diagnostic policy, so it was never enabled in production.

[Raw scaling samples](backlog-parallel.json) show:

| Workload | Serial at 2 workers | Parallel patch | Parallel parse |
| --- | ---: | ---: | ---: |
| Dense C | 40.71 ms | 43.95 ms | 44.07 ms |
| Many small objects | 23.38 ms | 26.47 ms | 28.69 ms |
| Debug C | 57.93 ms | 61.41 ms | 62.99 ms |
| Rust std | 17.85 ms | 18.75 ms | not prototyped for archives |

At eight workers debug parsing reaches 55.25 ms versus 57.95 ms serial, but the
ordinary and many-small cases still lose. Patching loses at every measured width.
The SDK phase trace also shows little time available in emission compared with
archive resolution and names. Keep the current serial paths.

An additional LTO symbol-name set and a code-buffer sizing scan were also removed:
they added work without a meaningful measured payoff. Preserve immutable input
order across LTO restarts, but recompute native/COMDAT winners when generated
objects retire; caching those winners without explicit invalidation is incorrect.

## LTO and exception investigation

[Cold/warm LTO](backlog-verified-lto.json) uses 12,000 input functions, most dead after LTO.
Warm ThinLTO uses about 31% fewer instructions. Full LTO cold/warm is effectively
unchanged: “cold” here means clearing the persistent cache, not cold filesystem
pages or a persistent worker process. Each link launches its own worker.

The retirement fixture uses 128-bit division to introduce `__divti3` during code
generation. A late native archive member also contains a weak definition of an
existing bitcode symbol, forcing another LTO round. Two `wasm-lto-worker` phases
are asserted in each trace. The runtime helper is a fixture stub; the runtime
assertion checks the separately exported `result` function, not division.
It retains 2,000 generated functions to exercise inactive-object storage.
The [accepted retirement runs](backlog-verified-retirement.json) check stable outputs
and repeated peak RSS. Warm ThinLTO verifies unchanged cache contents **and object
modification times**, and phase traces assert nonzero worker child CPU. This
separates actual cache reuse from merely observing a populated directory.
The [earlier cache experiment](backlog-retirement.json) and its
[control](backlog-retirement-before.json) explain why the additional LTO name set
was dropped: it did not reduce RSS and increased warm ThinLTO instructions.

The larger exception output is a documented retain-policy difference, not a
justification to drop explicit NO_STRIP symbols. See [the investigation](backlog-exceptions.md).

## Reproduction

Build the baseline and candidate packages with the matching LLVM toolchain.
Keep preparation and measurements separate, and do not run builds/tests alongside
performance measurements:

```sh
python3 scripts/wasm-backlog-corpus.py --directory /tmp/bald-backlog-corpus --prepare
python3 scripts/wasm-index-corpus.py --directory /tmp/bald-backlog-corpus
taskset -c 0,1 python3 scripts/wasm-backlog-corpus.py \
  --directory /tmp/bald-backlog-corpus --before /path/to/baseline/bald-wasm \
  --after /path/to/candidate/bald-wasm --report /tmp/corpus.json

taskset -c 0,1 python3 scripts/wasm-backlog-lto.py \
  --directory /tmp/bald-lto-corpus --linker /path/to/package/bin/bald-wasm \
  --clang /path/to/matching/clang --report /tmp/lto.json
# Add --retirement to exercise generated-object replacement.

taskset -c 0,1 python3 scripts/test-wasm-emscripten.py \
  --sdk /tmp/bald-wasm-emsdk --linker /path/to/package/bin/bald-wasm \
  --instructions /tmp/sdk.json --samples 7 --case cpp --case exceptions --linker-threads 2
python3 scripts/wasm-perf-gate.py /tmp/sdk-before.json /tmp/sdk.json
```

The persistent corpus manifest records input hashes; reports record binary hashes,
raw samples, output hashes and affinity. Paths to SDK archives and installed Rust
libraries/toolchains are version-specific. Rebuilding fixtures with another compiler
requires a new baseline. Instruction gates allow 3% drift, reject missing cases and
incomplete counters, and enforce unchanged SDK output size. Elapsed time is reported
but deliberately not gated.

## Validation of the accepted source

- 12 Wasm unit tests, including alias/boundary/truncation oracles; no failures.
- All 150 standalone Wasm regressions passed, with no skipped worker tests.
- All 33 Emscripten native/full/ThinLTO runtime cases and two signature checks passed.
- Four selected unified-driver regressions passed, including advanced partial LTO
  and memory64, plus timing and alias handling.
- Existing ELF and PE time-trace integration tests passed after the shared JSON change.
- Clippy with `-D warnings`, formatting, Python syntax and benchmark-gate tests passed.
- SDK and all twelve native corpus instruction/size gates passed. Every measured
  repetition of the accepted build produced the same bytes for its case.

Packaged artifact: `target/dist/bald-wasm-backlog-verified`, with the matching LLVM
22 backend. Binary hashes in the accepted reports identify the measured build.
The release package and generated workload inputs remain local artifacts; source,
reproduction scripts and raw measurements are committed.
