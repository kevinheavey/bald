# Routing small output-validation jobs

Measured 2026-09-12 against `107e039f`. A bounded caller-plus-helper route reduces
zlib final-link time by roughly 1–2% and reduces instructions on all eight
application final links. It does **not** eliminate every previous tradeoff:
small positive timing differences remain on several other workloads, and the
older serial-only validator still uses fewer instructions on synthetic controls.

## Reused mechanisms and rejected experiments

This follows the [existing routing discipline](../../../routing/README.md): use
already-known workload facts, keep decisions bounded, preserve thread overrides,
and measure complete links. The existing pool builder, worker-count policy,
serial validation oracle, captured application inputs and Wasm A/B/A benchmark
runner are reused. No new dependency, input scan or topology policy is added.

Rayon's `use_current_thread` documents leaked registry state for local pools;
it was not used. The earlier one-shot pool-lifetime experiment was also not
revived. An ordinary scoped thread guarantees helper completion before leaving
validation and supports repeated embedded calls without retaining an executor.

The first prototype used caller-plus-helper for every parallel-eligible module.
It improved near-cutoff cases and Lua final links, but independent executable
copies showed direct-link penalties: median +1.04% for JSON32, +0.51% for Lua32
and +0.71% for Lua64. That blanket schedule was not retained.

Hardware instruction samples on a single-function module also found work in our
operator loop that was absent from the library's serial loop. Assembly showed
extra per-operator register moves. Merely marking the range function `inline`
did not help. Isolating the body validator reduced synthetic instructions by
about 3%; this loop form is retained for scoped and serial-fallback ranges.
The existing inlined loop form remains on the large pool route.

The retained decision uses total function-body bytes, excluding section headers:

- Existing eligibility checks still require at least 32 KiB in each contiguous
  range and at least two allowed workers.
- Eligible work at or below 128 KiB uses the caller plus one scoped helper.
- Larger eligible work keeps the previous two-worker pool and loop form.
- Tiny/uneven work and one-thread requests remain serial. Failed thread or pool
  creation also falls back to serial, retaining both unconsumed ranges.

Both ranges finish before returning an error, with the left error first.
Structural checks, feature flags, metadata validation and atomic publication
are unchanged. The cutoff is a measured conservative band, not a claim that
128 KiB is a universal optimum. The revised route was selected after examining
the application measurements, so they are regression coverage, not an untouched
holdout validation of the new cutoff.

## Application results

[Final-link samples](application-validation-route-final.json) and
[direct-link samples](application-validation-route-direct.json) use identical
inputs, exact output hashes, CPUs 24/25, two requested threads, three warmups,
51 timing samples, nine separate hardware instruction samples and seven RSS
samples. All counters have at least 99% coverage. Builds, tests and profiles do
not overlap measured runs. Compilation and partial linking are excluded.

| Application | Final time | Final instructions | Direct time | Direct instructions |
|---|---:|---:|---:|---:|
| Emscripten JSON32 | +0.22% | -0.24% | +0.27% | -0.10% |
| Emscripten JSON64 | +0.24% | -0.21% | -0.29% | -0.06% |
| Emscripten Lua32 | +0.27% | -0.45% | +0.51% | -0.17% |
| Emscripten Lua64 | +0.28% | -0.43% | +0.33% | -0.16% |
| Emscripten zlib32 | -1.70% | -0.62% | -0.30% | -0.14% |
| Emscripten zlib64 | -2.26% | -0.61% | -0.05% | -0.15% |
| WASI Lua32 | +0.35% | -0.34% | +0.37% | -0.20% |
| WASI zlib32 | -1.42% | -0.44% | -0.81% | -0.24% |

Final A/A timing differences reach 1.91% on zlib64; direct controls reach 0.56%.
These fixed-file timings alone do not support fine-grained neutrality claims.
Median RSS changes range from 0 to +764 KiB final and -760 to +764 KiB direct;
coarse RSS observations do not establish a memory improvement.

Baseline SHA-256:
`5d20c0df9c3ed5aff376e9f992559f656da394ffac1edb1940911032ac2bba57`.
Candidate SHA-256:
`e29992eee9bff826d13dbca396ea869e79d77a64a738497db8455699dfdf27b5`.

## Executable-copy and small-workload controls

Following the project's [executable-copy findings](../../bench-replicas.md),
separate [final/synthetic](application-validation-route-replicas.json) and
[direct](application-validation-route-direct-replicas.json) runs use nine fresh
binary-copy pairs, randomized copy creation and workload order, and nine timing
samples per A/B/A arm per block. The existing Wasm `measure` function supplies
timing, hardware counters and exact byte checks. These are descriptive replica
checks, not a passing confidence-bound gate from `bench-replicas.py`; that
runner requires directly executable outputs and was not changed for Wasm.

Median block time changes versus the last commit:

| Workload | Candidate | A/A control |
|---|---:|---:|
| Final JSON32 | +0.42% | -0.10% |
| Final Lua32 | +0.28% | +0.01% |
| Final zlib64 | -1.98% | -0.18% |
| Final WASI zlib | -1.46% | -0.09% |
| Two 33,000-no-op bodies | -2.51% | -1.03% |
| Two 40,000-no-op bodies | -2.61% | -1.45% |
| One 90,000-no-op body | +1.02% | +0.31% |
| Tiny, one thread | +0.74% | +0.11% |
| Direct JSON32 | +0.63% | +0.02% |
| Direct JSON64 | +0.17% | -0.07% |
| Direct Lua32 | +0.45% | -0.18% |
| Direct Lua64 | +0.35% | +0.04% |
| Direct zlib64 | -0.22% | -0.43% |
| Direct WASI Lua | +0.64% | -0.23% |

The near-cutoff A/A differences are material: not all of their 2.5–2.6% apparent
gain can confidently be attributed to the change. Their instruction reductions
are about 3.7%. The single-body and tiny cases still show positive timing
differences despite using no helper. No universal speed-neutrality claim is made.

Against the [older serial-only binary](application-validation-route-serial-control.json)
at `844733a0`, eligible near-cutoff synthetic cases still use about 2% more
instructions, down from roughly 6% in the previous implementation. Single and
dominant-body cases retain about 1.7% extra instructions. Fixed-file timing of
these very short links is unstable and is not used to claim a large speedup.

[Thread controls](application-validation-route-threads.json) exercise requests
1/4/8 on two allowed CPUs: Lua32 time changes +0.11%/+0.06%/+0.37%, zlib64
+0.27%/-2.11%/-1.52%. This tests overrides, not four/eight-core scaling.
No cold-cache, LTO, other-host or whole-build performance claim is made.

## Correctness and reproduction

The validator oracle now covers exactly 128 KiB and just above it, alongside
serial/scoped/pool execution, feature handling and original error order. All 29
unit tests pass; clippy passes with the previously documented
`items_after_test_module` lint allowed.

With Node 20.20 explicitly selected, 155 integration tests pass and nine
LLVM-worker-dependent tests skip (164 total). The malformed-input runner checks
2,694 cases with zero bald failures. Crate formatting and diff checks pass.

```sh
cargo test -p bald-wasm --lib
NODE=/usr/bin/node taskset -c 24,25 uv run --script scripts/test-wasm.py target/release/bald-wasm
uv run --script scripts/test-wasm-malformed.py \
  --linker target/release/bald-wasm --reference /usr/bin/wasm-ld-18 \
  --directory /tmp/validation-route-malformed-new-run
```

[Injected pthread creation failures](application-validation-route-fallback.json)
exercise both the scoped helper and pool routes. Both produce byte-identical
output after serial fallback. One-thread controls make no pthread creation call.
This Linux fault injection uses a local `LD_PRELOAD` shim, only in test children.

Save the release binary from `107e039f`, retain the existing capture inputs, then:

```sh
cargo build --release -p bald-wasm
taskset -c 24,25 uv run --script scripts/bench-wasm-final.py \
  --capture-report scripts/results/wasm-2026-09-11/application-parser-speed.json \
  --before /path/to/107e039f-bald-wasm --linker target/release/bald-wasm \
  --directory /tmp/validation-route-final-new-run
```

Use `application-parser-direct-speed.json` for direct controls. Original
prototype reports, fixed replica drivers and fault-injection sources remain in
`/tmp/bald-validation-route.eaAMtg`; report paths identify every retained input.
