# String-pool construction and short integer decoding

Follow-up: [bounded parallel validation](application-validation-speed.md) removes
the evident final wall-time gap on this application set, with a small additional
instruction cost and documented small-workload regressions.

Measured 2026-09-12 against `18930688`. Final links of identical granular partial
objects retire 1.5–6.3% fewer user-mode instructions. JSON and Lua final times
improve by 0.6–1.0%, and WASI final times improve by 1.8–2.2%. Small Emscripten
zlib timing changes are inconclusive. All final and direct outputs are
byte-identical to the baseline.

## Why granular layout costs more

Temporary phase instrumentation separated data sorting, string-pool construction,
address assignment and the rest of layout. In the Lua wasm32 comparison,
string-pool construction accounted for about 0.16 ms of the added layout work;
sorting contributed about 0.02 ms. The instrumentation was removed before
production benchmarking.

The merged Lua partial object has five data segments, including one mergeable
string segment with alignment exponent 4. That alignment prevents the final
linker's alignment-zero string pooling. The granular object has 221 data
segments, including 88 string segments, 86 with alignment zero. Pooling those
strings performs useful work that the merged layout prevented; it contributes
to the existing size savings. Removing the work would not preserve output.

A denser cycle sample also identified integer decoding during object input as
a relevant cost. Granular objects contain additional segment metadata, while
relocation offsets and symbol indices repeatedly take the multi-byte decoder.

## Retained changes

- Cache reversed string keys in one buffer per pool, then sort borrowed slices.
  Retain only the sorted IDs and release the buffer before emitting pool bytes.
  This replaces a separate allocation for every distinct string without
  changing suffix ordering or input-offset mappings.
- Decode two- and three-byte unsigned integers directly after checking their
  bounds and terminating bytes. Four/five-byte and invalid encodings retain
  the general decoder.
- Decode one-byte signed i32 offsets/addends directly, including negative
  values; longer and invalid encodings retain the general decoder.

The string-buffer experiment alone produced mixed Emscripten timings. The
retained combination showed instruction reductions across all eight final-link
and all eight direct-link workloads. Decoder tests compare returned values,
errors and cursor positions against the previous general paths, including
truncations and noncanonical encodings. Existing string-pool oracle tests check
exact bytes and every input offset.

## Same-input measurements

[Final-stage raw results](application-layout-final-speed.json) and
[direct-link raw results](application-layout-direct-speed.json) include commands,
input/binary hashes, samples, output hashes and sizes, and peak RSS.
Baseline SHA-256 is
`b6484a8508b809b22f010b8af1616e6ef75cf53f2538d22ba1f47888b80a8f76`;
candidate SHA-256 is
`a49fa87eb94ee0f4591cb78004d61c93b3533510714855bceb4d14f665c6201f`.

CPUs 24/25, two linker threads, three warmups, 51 timing samples, nine separate
instruction samples, and randomized A/B/A-control order. All counters have at
least 99% coverage. Seven separate peak-RSS samples follow timing. No builds,
profiling or regression tests overlap the production benchmark runs. Inputs
are warm, and output files are recreated. Compiler drivers, partial linking,
Binaryen and runtime execution are excluded from these final/direct timings.

Percent changes versus identical-input baseline; negative is better:

| Application | Final time | Final instructions | Direct time | Direct instructions |
|---|---:|---:|---:|---:|
| Emscripten JSON32 | -0.96% | -3.67% | -0.58% | -3.75% |
| Emscripten JSON64 | -0.83% | -3.42% | -0.66% | -3.40% |
| Emscripten Lua32 | -0.90% | -2.93% | +0.30% | -1.30% |
| Emscripten Lua64 | -0.59% | -2.68% | +0.29% | -1.14% |
| Emscripten zlib32 | -0.17% | -1.66% | +0.48% | -1.22% |
| Emscripten zlib64 | +0.24% | -1.50% | +0.40% | -1.09% |
| WASI Lua32 | -2.16% | -5.23% | -0.48% | -1.99% |
| WASI zlib32 | -1.80% | -6.34% | +0.16% | -2.21% |

Maximum absolute A/A timing differences are 0.33% for final links and 0.16%
for direct links. Small positive direct timings remain; this is not proof of
universal speed neutrality. Median peak-RSS changes range from -764 to +764
KiB for final links and -764 to +736 KiB for direct links. Individual samples
show coarse jumps; no general memory reduction is claimed.

## Remaining merged-policy gap

The separate [policy comparison](application-layout-policy-speed.json) compares
the baseline binary's explicitly merged partial route with the candidate's
granular default route. It uses 51 timing and nine counter samples, A/A controls,
fresh compiler-expanded captures from the same acceptance inputs, and verifies
the candidate's exact same-policy partial and final bytes against the baseline.
Partial and final stages are measured separately.

| Application | Final time vs merged baseline | Final instructions vs merged baseline |
|---|---:|---:|
| Emscripten JSON32 | +0.42% | -2.65% |
| Emscripten JSON64 | +0.68% | -2.42% |
| Emscripten Lua32 | +3.51% | +1.44% |
| Emscripten Lua64 | +3.37% | +1.65% |
| Emscripten zlib32 | +4.45% | +1.28% |
| Emscripten zlib64 | +4.23% | +1.31% |
| WASI Lua32 | +1.56% | -2.05% |
| WASI zlib32 | -0.75% | -4.42% |

An [initial same-binary comparison](application-layout-policy-before.json) at
`18930688` (31 timing and five counter samples) measured final instruction
penalties of 4.50%/4.44% for Emscripten Lua32/64 and 3.00%/2.85% for zlib32/64.
The penalty is smaller, but remains. Combined partial-plus-final instructions
are now below the merged baseline in every case in the full policy comparison;
combined times are still 0.6–1.6% higher. These measurements do not close the
speed-neutrality requirement. No cold-cache, LTO, other-thread-count or
whole-build timing claim is made.

## Validation and reproduction

Save a production release binary from `18930688`, retain the capture directories
referenced by the previous JSON reports, then run:

```sh
cargo build --release -p bald-wasm
taskset -c 24,25 uv run --script scripts/bench-wasm-final.py \
  --capture-report scripts/results/wasm-2026-09-11/application-parser-speed.json \
  --before /path/to/bald-wasm-before --linker target/release/bald-wasm \
  --directory /tmp/layout-final-new-run
```

Use `application-parser-direct-speed.json` and a new directory for direct
controls. Reproduce the merged-policy comparison with:

```sh
taskset -c 24,25 uv run --script scripts/bench-wasm-partial-size.py \
  --applications /tmp/bald-wasm-size.IxeoAI/applications \
  --before /path/to/bald-wasm-before --linker target/release/bald-wasm \
  --directory /tmp/layout-policy-new-run --report /tmp/layout-policy-new-run.json \
  --samples 51 --counters 9
```

The 28 Rust unit tests pass, including the expanded unsigned decoder oracle,
new signed decoder oracle, and string-pool byte/address oracles. Crate
formatting and diff checks pass. Clippy passes with the previously documented
`items_after_test_module` lint in `dwarf.rs` allowed. With Node 20.20 explicitly
selected, 155 integration tests pass and nine LLVM-worker-dependent tests skip
(164 total). The malformed-input runner checks 2,694 cases with zero bald
failures; reference observations are separate.

```sh
NODE=/usr/bin/node taskset -c 24,25 uv run --script scripts/test-wasm.py target/release/bald-wasm
cargo test -p bald-wasm --lib
uv run --script scripts/test-wasm-malformed.py \
  --linker target/release/bald-wasm --reference /usr/bin/wasm-ld-18 \
  --directory /tmp/layout-malformed-new-run
```
