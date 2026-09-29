# wasmparser validator fork

## Decision and scope

Adopt a vendored 0.258.0 fork with checked in-place numeric stack updates,
allocation-free stack truncation outside `try-op`, and lazy initialization
tracking for defaultable locals. This is an algorithmic validator change,
not the earlier rejected reader-inlining experiment. Public APIs, features,
validation checks, precise error behavior and upstream licenses are preserved.
See [the maintenance notes](../../../../third-party/wasmparser/BALD-PATCH.md)
and [the complete upstream diff](upstream.patch).

The justification is a repeatable reduction in retired instructions and an
upstream-comparison test harness for further work. **These measurements do not
establish a meaningful whole-link elapsed-time improvement or show that
wasmparser generally falls below Bald's performance requirements.** No cold
build-time improvement is claimed.

## Measurements

Bald base `cf7b71c7`, rustc 1.97.1, release ThinLTO, one codegen unit, no PGO,
on the same 96-logical-CPU EPYC 9454P host as the preceding experiment. The
control is pristine upstream vendored at the same path as the fork. This
separates algorithm changes from registry-to-path code-generation differences.
Compilation and tests did not run alongside timed measurements.

Each of two passes used 51 wall samples, 11 user-instruction samples, three
warmups and three RSS samples per arm/case, with randomized A/B/A ordering.
Inputs are identical, filesystem caches warm, and output paths fresh. All
outputs match the control byte-for-byte. Percentages are relative to the first
control arm; negative means less. A/A measures the unchanged control again.

| Case | Initial time | Repeat time | Initial A/A time | Repeat A/A time | Initial instructions | Repeat instructions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| wasi-zlib-auto | -2.03% | +2.11% | -0.49% | +0.48% | -1.15% | -1.27% |
| wasi-zlib-1 | +0.83% | +1.59% | +1.20% | +1.94% | -1.23% | -1.23% |
| rust-pulldown-cmark-auto | -3.89% | -1.31% | -3.93% | -2.33% | -1.18% | -1.19% |
| rust-pulldown-cmark-1 | +0.06% | -38.09% | -24.24% | +1.19% | -1.21% | -1.21% |
| rust-ripgrep-auto | +0.58% | +0.72% | -0.65% | +0.80% | -1.70% | -1.53% |
| rust-ripgrep-1 | -0.10% | -0.20% | +2.13% | -0.07% | -1.63% | -1.63% |
| app-emscripten-json-32-native-auto | +0.43% | +1.09% | -0.45% | -0.00% | -0.64% | -0.64% |
| app-emscripten-json-32-native-1 | -1.70% | -5.83% | +0.34% | +19.66% | -0.66% | -0.65% |

Unpinned pulldown-cmark single-thread timings were again bimodal; the repeat's
large apparent speedup is not credible evidence for the patch. A follow-up
pinned all four single-thread cases to logical CPU 24 and used 101 wall samples
per arm (11 instruction samples, three RSS samples):

| Case | Time | A/A time | Instructions |
| --- | ---: | ---: | ---: |
| wasi-zlib-1 | +0.16% | +0.11% | -1.23% |
| rust-pulldown-cmark-1 | +0.28% | -0.05% | -1.21% |
| rust-ripgrep-1 | -0.22% | +0.01% | -1.63% |
| app-emscripten-json-32-native-1 | +0.82% | -0.08% | -0.66% |

Instructions fall roughly 0.6–1.7% across the full application links. Fixed-CPU
wall changes range from -0.22% to +0.82%; there is no broad speedup. The text
section shrinks by 13,816 bytes (6,068,806 to 6,054,990). RSS raw samples are
retained; no memory-usage improvement is inferred from these noisy process peaks.

Exploratory stack-only changes saved about 0.5–1.3% of instructions. An optional
SIMD UTF-8 experiment did not improve the result and was removed, including its
dependency. The shipped fork changes validator algorithms only.

## Validation

- 46,959 module comparisons against checksummed pristine upstream: 2,000
  generated modules, mutations, truncations, explicit stack/frame/type/local
  cases, feature restrictions, and eight linked application outputs. Acceptance,
  error messages and offsets match. Another 19,056 string-reader comparisons match.
- Debug `try-op`: 5,551 module comparisons and 19,056 string comparisons match;
  upstream's per-operator rollback-state assertions are enabled.
- Upstream default and all-feature suites each pass 39 unit, three integration
  and 24 doc tests,
  including a new local-state materialization/reuse test.
- All 18 application runtime checks pass. Every measured output matches upstream.
- Wasm Clippy with warnings denied, Windows GNU cross-check, cargo-fuzz target
  builds, minimal/no-default-feature and production-feature library checks pass.
- Workspace run: 1,454 passed, one ignored, one failed. The failure is
  `native_lto_worker::mixed_native_resolution_keeps_winners_and_restores_optimization`
  (`arm64-apple-macos11: no optimization gain`), also present in the retained
  pre-fork `/tmp/bald-baseline-test.log`. This run is not an all-green workspace gate.
- Crate-size guard passes for 344 first-party crates. Workspace formatting still
  reports pre-existing differences in bald-input-archive, bald-input-types and
  bald-output-apply-riscv64; those files are unchanged here.

The published crate omits path-only test dependencies; these are restored in
its manifest. Four test-only empty-iterator assertions need explicit types with
current Rust/serde_json. Upstream's unit tests also assume std/component-model
and do not compile in the production feature subset; that subset is checked as
a library and exercised through Bald's tests. Default and all-feature upstream
tests are CI gates, alongside the release and rollback differential oracles.

## Reproduction

Run the commands in the fork's maintenance notes for correctness. The archived
JSON contains raw timing/counter/RSS samples, commands, binary/input hashes and
host metadata. `captures.json` references retained corpus paths, not portable
copies of the application inputs. Raw logs and binaries are under
`/tmp/bald-wasmparser-stack` on this host.

```sh
python3 scripts/bench-wasm-final.py \
  --capture-report scripts/results/wasm-2026-09-18/wasmparser-fork/captures.json \
  --before /tmp/bald-wasmparser-stack/control-bald-wasm \
  --linker /tmp/bald-wasmparser-stack/lazy-bald-wasm \
  --directory /tmp/new-wasmparser-measurement \
  --samples 51 --counters 11 --rss-samples 3
```

For the affinity diagnostic, use `taskset -c 24`, `captures-pinned.json`, and
`--samples 101`. Never run builds or tests concurrently with timed measurements.
