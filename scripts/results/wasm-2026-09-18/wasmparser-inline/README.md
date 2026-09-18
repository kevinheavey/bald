# wasmparser fork experiment: checked-reader inlining

## Decision

**Do not adopt this patch as a production fork.** It consistently reduces
retired instructions by about 0.3–0.6%, but does not demonstrate a repeatable
whole-link speedup on the captured application set. The experiment and its
reproduction inputs are retained for future work. Cargo dependencies remain
on the registry release; no validation or bounds checks were removed.

## Candidate

The local fork is wasmparser **0.258.0**, upstream commit
`5c6d31c78f8bd503f558441ef9c732950a141d1a`, registry checksum
`d9a61719f93a87b16d325921e251800c4833f8fab50fa21c7de73aed50086313`.
The entire change is two `#[inline]` annotations on `BinaryReader::read_bytes`
and `BinaryReader::read_reader`; see [candidate.patch](candidate.patch).
These preserve all signatures, error handling, bounds checks, and features.
`read_reader` was present in the preceding runtime profiles. The hypothesis
was that inlining these small methods would remove call/return overhead and
allow redundant checks to collapse across caller boundaries.

Both binaries were built from Bald commit `ac3f87ac` with rustc 1.97.1, release
ThinLTO and one codegen unit, without PGO. The control also uses an unmodified
local copy of wasmparser at the **same path** as the candidate. This avoids
conflating registry-to-path dependency changes with the patch. Only the two
annotations differ. The source copy and binaries remain under
`/tmp/bald-wasmparser-experiment`.

## Results

51 wall-clock samples, 11 whole-process user-instruction samples, three warmups,
and three RSS samples per arm and case. Existing `bench-wasm-final.py` runs
randomized A/B/A controls on identical inputs and checks output hashes.
Negative deltas mean less time/work; A/A is the unmodified binary measured again.

| Case | Control ms | Candidate ms | Time delta | A/A time delta | Instructions delta |
| --- | ---: | ---: | ---: | ---: | ---: |
| wasi-zlib-auto | 7.22 | 7.24 | +0.33% | +1.29% | -0.63% |
| wasi-zlib-1 | 7.19 | 7.20 | +0.14% | -0.21% | -0.58% |
| rust-pulldown-cmark-auto | 17.38 | 17.34 | -0.23% | +0.12% | -0.50% |
| rust-pulldown-cmark-1 | 21.20 | 20.12 | -5.11% | -0.36% | -0.52% |
| rust-ripgrep-auto | 41.74 | 41.81 | +0.17% | -0.25% | -0.42% |
| rust-ripgrep-1 | 52.08 | 51.88 | -0.38% | -0.72% | -0.34% |
| app-emscripten-json-32-native-auto | 23.43 | 23.72 | +1.21% | -1.42% | -0.34% |
| app-emscripten-json-32-native-1 | 24.11 | 23.91 | -0.82% | -0.11% | -0.34% |

Automatic-thread elapsed results have mixed signs in the initial pass. The
repeat again showed no consistent gain across all four automatic cases: zlib
-2.21%, pulldown-cmark -0.16%, ripgrep -1.90%, and C++ JSON +0.46%. A/A variation
was +0.24%, +1.91%, -1.61%, and -0.63%, respectively.

The large pulldown-cmark one-thread change was unstable: -5.11% in the initial
pass and -26.99% in the repeat, with broadly overlapping/bimodal distributions.
A follow-up fixed affinity to logical CPU 24, used 101 samples per arm, and
measured **+0.49%** candidate time while instructions still fell **0.52%**.
This does not support treating the unpinned median shift as a speedup from the
patch. We did not attempt to isolate the source of the host/scheduling variation.

The text section grows by 1,376 bytes (6,069,086 to 6,070,462). No conclusion
about cold build performance or peak memory improvement is drawn from this
experiment. This rejects only this small inlining patch, not the possibility
of useful algorithmic improvements in wasmparser.

## Validation and measurement limits

- 29 parsing/type/validation tests passed with the patched dependency, including
  existing malformed-input and differential validation coverage.
- All outputs matched the control byte-for-byte, including the repeated and
  affinity-pinned measurements.
- All 18 retained application runtime checks passed on candidate output.
- Timings include a fresh linker process and fresh output with warm filesystem
  caches. Compilation and application execution are outside timed samples.
- Initial, repeat, and pinned raw results include binary and input hashes,
  exact commands, individual samples, and counter running percentages.
- An earlier run overlapped test compilation and was abandoned; it is excluded
  from the checked-in results. All reported benchmark passes ran after it ended.

## Reproduction

Copy the registry's wasmparser 0.258.0 source into a temporary directory. Build
an unmodified control with a command-line-only Cargo patch, save the binary,
apply `candidate.patch` to that same source directory, rebuild, and save the
candidate binary. For example, with the source at the retained path:

```sh
cargo build --release --offline -p bald-wasm \
  --config 'patch.crates-io.wasmparser.path="/tmp/bald-wasmparser-experiment/wasmparser"'
```

The command-line patch changes Cargo.lock's source entry temporarily. Restore
the saved lockfile and rebuild without that override after the experiment.
Do not add the override to the production manifest on the strength of these
results. The patch is based on the upstream crate, licensed under
Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT.

With saved control/candidate binaries and the external captures available:

```sh
python3 scripts/bench-wasm-final.py \
  --capture-report scripts/results/wasm-2026-09-18/wasmparser-inline/captures.json \
  --before /tmp/bald-wasmparser-experiment/control-bald-wasm \
  --linker /tmp/bald-wasmparser-experiment/candidate-bald-wasm \
  --directory /tmp/new-wasmparser-comparison \
  --samples 51 --counters 11 --rss-samples 3
```

## Upstream API churn

Upstream does not guarantee API stability or a fixed release schedule.
`wasmparser` uses `0.X.Y`; routine coordinated wasm-tools releases increment
`X`, which Cargo treats as a compatibility boundary. That does **not** mean every
release changes an API Bald uses. [Versioning policy](https://github.com/bytecodealliance/wasm-tools#versioning-and-releases).

Recent coordinated non-patch releases were July 7, July 20, July 30, August 10,
August 19, August 24, and September 10, 2026: roughly one to three weeks apart.
Concrete API changes include renaming `BinaryReaderError` to `Error` in
[0.253.0](https://github.com/bytecodealliance/wasm-tools/releases/tag/v1.253.0)
and switching file offsets from `usize` to `u64` in
[0.257.0](https://github.com/bytecodealliance/wasm-tools/releases/tag/v1.257.0).
The latest coordinated release checked was
[0.259.0 on September 10](https://github.com/bytecodealliance/wasm-tools/releases/tag/v1.259.0).

Bald currently resolves 0.258.0. A `0.258.0` Cargo requirement does not silently
upgrade to 0.259.0. A small pinned patch can be rebased when an upgrade is useful;
a broader fork would also need to track validation fixes and evolving Wasm
proposals. This experiment adds no public API, making its maintenance burden
small, but its measured benefit is too small to justify adopting it locally.
