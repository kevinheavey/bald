# Bounded parallel output validation and borrowed segment inputs

Follow-up: [small-job routing and scoped scheduling](application-validation-route.md)
reduces the scheduling and instruction costs, with remaining tradeoffs recorded.

Measured 2026-09-12 against `6eda995b`. On identical granular partial inputs,
final-link wall time falls 6% for Emscripten JSON, 10% for Emscripten Lua, and
4% for Emscripten zlib. All outputs remain byte-identical. This exchanges about
0.3–1.1% more user-mode instructions for lower latency; it is not a CPU-work
reduction or a universal speedup.

## Implementation

Segment names borrow their UTF-8-checked input storage, string grouping borrows
its keys, and unrelocated pending data borrows its original bytes. Output pools
still own their names and patched data still owns its bytes. Input lifetimes
already cover the whole link. This removes repeated allocations without changing
segment ordering, string pooling, relocation processing, or output layout.

Output validation still uses wasmparser with precisely the previous feature set.
All structural checks finish first, as in `Validator::validate_all`. Independent
function bodies are then split into two contiguous ranges near half the code
bytes. Each range reuses its own validator allocations. Both jobs complete and
the left error takes precedence, preserving original function-error order.
Structural errors still precede function errors. Validation remains before
atomic publication, and relocatable metadata validation is unchanged.

A separate, normally torn-down pool has at most two workers, even when the
caller requests four or eight. Each range must contain at least 32 KiB of code.
Small/uneven workloads and one-thread settings run serially; pool creation
failure also falls back to serial. An experimental one-shot pool-lifetime helper
gave inconsistent results and was not retained. No new dependency was added.

## Same-input application measurements

[Final-link samples](application-validation-final-speed.json) and
[direct-link samples](application-validation-direct-speed.json) contain commands,
input/binary hashes, output hashes and sizes, memory observations and controls.
Baseline SHA-256:
`a49fa87eb94ee0f4591cb78004d61c93b3533510714855bceb4d14f665c6201f`.
The candidate hash is recorded in each report.

CPUs 24/25, two requested linker threads, three warmups, 51 wall-time samples,
nine separate hardware instruction samples with at least 99% counter coverage,
and randomized A/B/A-control order. Seven separate peak-RSS samples follow.
Inputs are warm and outputs recreated; no builds, tests or other profiling
overlap measured runs. Compilation, partial linking, Binaryen and runtime
execution are outside these final/direct measurements.

Percent changes against identical-input baseline; negative is better:

| Application | Final time | Final instructions | Direct time | Direct instructions |
|---|---:|---:|---:|---:|
| Emscripten JSON32 | -5.96% | +0.32% | -3.17% | +0.15% |
| Emscripten JSON64 | -6.42% | +0.35% | -1.49% | +0.08% |
| Emscripten Lua32 | -10.24% | +1.08% | -4.37% | +0.18% |
| Emscripten Lua64 | -10.37% | +1.09% | -4.60% | +0.18% |
| Emscripten zlib32 | -3.96% | +1.00% | -0.56% | +0.35% |
| Emscripten zlib64 | -3.77% | +1.08% | -0.66% | +0.35% |
| WASI Lua32 | -7.89% | +0.84% | -5.24% | +0.16% |
| WASI zlib32 | -1.40% | +0.71% | -0.88% | +0.36% |

Maximum absolute A/A timing differences are 0.29% final and 0.21% direct.
Median peak-RSS changes range from -760 to +772 KiB final and -12 to +768 KiB
direct. Samples exhibit coarse jumps; no memory improvement is claimed.

## Remaining policy difference

The [policy comparison](application-validation-policy-speed.json) measures
baseline merged partial inputs against candidate granular inputs, with 51 timing
and nine instruction samples and exact same-policy partial/final byte checks.
Its baseline is the newer `6eda995b`, not the `b1475601` used in the previous
layout report, so the percentage columns should not be directly subtracted.

| Application | Final time vs merged baseline | Final instructions vs merged baseline |
|---|---:|---:|
| Emscripten JSON32 | -5.85% | +1.20% |
| Emscripten JSON64 | -5.63% | +1.18% |
| Emscripten Lua32 | -6.74% | +5.20% |
| Emscripten Lua64 | -6.93% | +5.10% |
| Emscripten zlib32 | +0.43% | +3.90% |
| Emscripten zlib64 | -0.20% | +3.78% |
| WASI Lua32 | -4.51% | +3.94% |
| WASI zlib32 | +0.16% | +2.79% |

JSON and Lua improve; zlib is near parity, not demonstrably faster. The zlib32
A/A control difference is +0.40%, zlib64 -0.22%, and WASI zlib -0.25%.
Combined partial-plus-final time ranges from -4.19% to +0.30%; combined
instructions remain 1.51–2.19% above this merged baseline. The previous
3–4% final wall-time penalty is no longer evident in these runs, but instruction
neutrality is not achieved. No cold-cache, LTO or whole-build claim is made.

## Scheduling controls and limits

[Thread controls](application-validation-threads-speed.json) use 31 timing,
five instruction and three RSS samples on the same two-CPU affinity. Lua32
changes -0.37% with one thread and about -10.4% with four/eight requested threads.
Zlib64 changes +0.52% with one and -1.6%/-1.9% with four/eight. These requests
exercise sizing overrides, not physical four/eight-core scaling.

[Synthetic controls](application-validation-synthetic-speed.json) retain no-op
functions with garbage collection disabled: tiny, just below/above the 64 KiB
total cutoff, balanced 40 KiB bodies, one 90 KiB body, a tiny/90 KiB pair, and a
40 KiB/500 KiB pair, with one/two requested threads. Output hashes all match.
The just-above and balanced two-thread cases regress 3.8%/3.4%, about 50–55
microseconds per invocation; byte count is only a rough validation-work estimate.
Other small changes and one-thread code-layout effects also remain. The cutoff
avoids unbounded startup costs, but does not guarantee every eligible module
benefits. Synthetic inputs and exact commands are retained at report paths.

## Correctness and reproduction

The new validator oracle compares success and exact first-error text with
wasmparser's serial validator at thread requests 1/2/4/8. Cases include empty,
single, uneven and balanced bodies, invalid left/right bodies, structural-error
precedence, SIMD and large custom sections with little code.

All 29 Rust unit tests pass. With Node 20.20 explicitly selected, 155 integration
tests pass and nine LLVM-worker-dependent tests skip (164 total). The malformed
runner checks 2,694 cases with zero bald failures; reference observations are
separate. Crate formatting and diff checks pass. Clippy passes with the existing
`items_after_test_module` lint in `dwarf.rs` allowed.

```sh
cargo test -p bald-wasm --lib
NODE=/usr/bin/node taskset -c 24,25 uv run --script scripts/test-wasm.py target/release/bald-wasm
uv run --script scripts/test-wasm-malformed.py \
  --linker target/release/bald-wasm --reference /usr/bin/wasm-ld-18 \
  --directory /tmp/validation-malformed-new-run
```

Save a release binary from `6eda995b`, retain the captured inputs referenced by
the reports, and build the candidate:

```sh
cargo build --release -p bald-wasm
taskset -c 24,25 uv run --script scripts/bench-wasm-final.py \
  --capture-report scripts/results/wasm-2026-09-11/application-parser-speed.json \
  --before /path/to/bald-wasm-before --linker target/release/bald-wasm \
  --directory /tmp/validation-final-new-run
```

Use `application-parser-direct-speed.json` for direct links. For policy checks:

```sh
taskset -c 24,25 uv run --script scripts/bench-wasm-partial-size.py \
  --applications /tmp/bald-wasm-size.IxeoAI/applications \
  --before /path/to/bald-wasm-before --linker target/release/bald-wasm \
  --directory /tmp/validation-policy-new-run \
  --report /tmp/validation-policy-new-run.json --samples 51 --counters 9
```
