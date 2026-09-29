# Final-link string lookup and segment-name allocation

The subsequent [layout and decoding pass](application-layout-speed.md) measures
the remaining merged-policy gap and adds further output-preserving improvements.

Measured 2026-09-12 against `40c1a59c`, using the production release profile.
Final links of the same granular partial objects retire 1.2–5.7% fewer user-mode
instructions. WASI Lua and zlib finish 1.6% and 2.5% faster. Emscripten timings
change by less than 1%. All eight final outputs and all eight direct-link
controls are byte-identical to the baseline, retaining the previous size savings.

## Changes and evidence

A 1,000-link Lua cycle profile put about 6% of sampled cycles in
`Strings::address`, with additional coordinate hashing in hash helpers. String
pieces now live in a vector; a compact index maps object/segment coordinates to
piece IDs using the existing `IndexedValues`/`RaggedTable` storage. Rows stop at
their last pooled item. Missing entries remain distinct from piece zero.
If row metadata plus indexed slots would exceed `max(1024, 4 * piece_count)`,
the index uses a sparse hash map. This bounds auxiliary array storage to about
8 KiB or 32 bytes per pooled input on this 64-bit host, plus the final row offset.
Unit tests exercise holes, missing bases, multiple pools, end offsets, suffixes,
and million-scale sparse object and section coordinates.

Temporary output-segment records now borrow names until grouping finishes.
Only actual output segments acquire owned names. This avoids allocating and
freeing a name for every granular data chunk that merges into a shared segment.

Caching data sort keys and reusing zero-addend symbol values were evaluated
separately and removed: their modest instruction savings did not establish a
timing benefit. The retained changes leave relocation arithmetic and segment
ordering unchanged.

## Measurements

[Final-stage raw results](application-final-speed.json) and
[direct-link raw results](application-final-direct-speed.json) record commands,
input and binary hashes, all samples, output hashes and sizes, and CPU affinity.
The baseline SHA-256 matches the candidate in the previous parser report.

Both runs use CPUs 24/25, `--threads=2`, three warmups, 51 timing samples,
nine separate instruction samples, and randomized candidate/baseline/A/A-control
ordering. All counters have at least 99% coverage. Seven peak-RSS measurements
per binary follow timing. Builds and regression tests do not overlap these
measurements. Inputs are warm; output files are recreated on every run.
Compiler drivers, partial linking, Binaryen and runtime execution are excluded.

Percent changes versus the same-input baseline; negative is better:

| Application | Final time | Final instructions | Direct time | Direct instructions |
|---|---:|---:|---:|---:|
| Emscripten JSON32 | -0.07% | -1.40% | +0.24% | -0.65% |
| Emscripten JSON64 | -0.34% | -1.37% | -0.20% | -0.65% |
| Emscripten Lua32 | -0.32% | -1.59% | +0.28% | -1.27% |
| Emscripten Lua64 | -0.06% | -1.54% | +0.23% | -1.23% |
| Emscripten zlib32 | -0.31% | -1.27% | +0.57% | -0.43% |
| Emscripten zlib64 | -0.75% | -1.20% | +0.16% | -0.41% |
| WASI Lua32 | -1.62% | -4.53% | -1.10% | -1.39% |
| WASI zlib32 | -2.51% | -5.66% | -1.21% | -3.50% |

Final-stage A/A timing differences reach 0.33%; small Emscripten timing changes
are not strong evidence of a gain. Direct timings likewise do not establish
universal speed neutrality: some small positive changes remain. Final-stage
median peak RSS is unchanged or lower (4–768 KiB); these coarse samples do not
establish a general memory reduction.

This comparison isolates implementation changes against the existing granular
policy. It does **not** establish that every earlier final-stage regression
against merged partial data has been eliminated, or characterize LTO, cold
caches, other thread counts, or whole-build time.

## Validation and reproduction

The 27 Rust unit tests and eight shared benchmark-harness tests pass. With
Node 20.20, the integration suite passes 155 tests with nine LLVM-worker-dependent
skips (164 total). The new
benchmark reuses the existing paired measurement and byte-check helpers.
Crate formatting and diff checks pass. Strict all-target Clippy finds the
pre-existing `items_after_test_module` warning in `dwarf.rs`; it passes with
that single lint allowed.

The default Node 24.10 runtime rejects the test harness's numeric memory64
limits. The same failure reproduces with the saved baseline. Use the installed
Node 20.20 runtime explicitly for the existing integration harness.

Retain the application capture directories referenced by the prior JSON
reports, save a release binary from `40c1a59c`, then build the candidate:

```sh
cargo build --release -p bald-wasm
taskset -c 24,25 uv run --script scripts/bench-wasm-final.py \
  --capture-report scripts/results/wasm-2026-09-11/application-parser-speed.json \
  --before /path/to/bald-wasm-before --linker target/release/bald-wasm \
  --directory /tmp/final-link-new-run
```

For direct controls, use `application-parser-direct-speed.json` and a new
directory. Each output directory must not exist. Results are written to
`results.json` inside it. Hardware counter access is required.

```sh
NODE=/usr/bin/node taskset -c 24,25 uv run --script scripts/test-wasm.py target/release/bald-wasm
cargo test -p bald-wasm --lib
uv run --script scripts/test-bench-wasm-partial-size.py
```
