# Recursive types without wasmparser validation

Baseline: `e7827561`. The replacement adds `bald-wasm-rec-types` (192 source
lines) and `bald-wasm-type-check` (139). The existing `bald-wasm-types` crate
shrinks to 398 lines including its unit tests. All counts are physical lines
under `src/`; every first-party crate remains below 1,000.

The new codec uses Bald's binary primitives and packed value types. Existing
recursive group shapes, dependency keys, equivalence traversal and output
interning remain in use. Direct encoding avoids cloned upstream type objects,
generic reencoding and temporary type-section wrappers. Type checks no longer
serialize and validate a synthetic module.

The checker enforces parent ordering, finality, the 63-level hierarchy limit,
composite-kind compatibility, struct width, mutable-field invariance, immutable
field covariance, function parameter contravariance/result covariance, reference
nullability and the supported abstract/concrete heap-type lattice. Canonical
whole-group identities distinguish members of a recursive group and equate
identical groups across input namespaces. References are checked against earlier
groups or their own group during shape construction, including dead types.
Inputs without a declared subtype need no extra subtype-checking pass.

Shared, exact, descriptor and continuation types remain unsupported. Type,
parameter, result and field limits are retained. No function-body or whole-program
validation is introduced. Explicit singleton groups still canonicalize like
implicit groups; empty groups and appending shifted sections retain their prior
behavior.

Production wasmparser now enables only `features` and `simd`, through the
remaining DSO/interface uses. Its `validate` and `hash-collections` features are
only requested by development oracles. This removes the recursive-type path,
not all remaining wasmparser usage. No cold-build speedup or precise count of
deletable vendored lines is claimed.

Wasmparser's [upstream manifest](https://raw.githubusercontent.com/bytecodealliance/wasm-tools/main/crates/wasmparser/Cargo.toml)
and the pinned source expose recursive types and validation inside the main
crate, not as a smaller standalone recursive-type dependency. The replacement's
performance is measured below; no claim of maximal possible performance is made.

## Validation

The previous production implementation is frozen in `tests/support/old_types.rs`
and is used only by tests, fuzzing and the benchmark. Comparisons cover acceptance,
modern-type detection, canonical/shifted bytes, function arities, equivalence,
interned maps/output and appending a shifted namespace. Tests include 20,000
deterministic generated type sections, the abstract reference lattice across
all composite kinds and nullabilities, canonical dependency identities, recursive
subtyping, depth/arity/field limits and unsupported proposals.

Differential fuzzing: 336,145 runs in 91 seconds, with raw sections, explicit
group wrappers and structurally generated groups; no mismatch or crash.

Integration: 186 tests, 9 environment skips; GC: 46 tests each for wasm32 and
memory64; linker contract: 5; malformed inputs: 2,694 with no failures.
Emscripten dynamic linking, including partial links, memory64/table64, dependency
loading, symbolic binding and PIE, passes. Unit/differential tests, strict Clippy,
the Windows cross-check, locked fuzz manifest check and crate-size check pass.

## Component benchmark

Release build pinned to CPU 24; 10,000 groups per input, ten parse/check/intern
iterations per sample, four warmup pairs, 31 alternating baseline/candidate
samples. The baseline is the frozen previous production implementation compiled
in the same benchmark executable. [Raw samples](component.jsonl).

| Input | Before ms | After ms | Speedup |
| --- | ---: | ---: | ---: |
| flat | 2.999 | 1.514 | 1.98× |
| structs | 5.718 | 1.303 | 4.39× |
| recursive | 13.272 | 2.501 | 5.31× |
| subtypes | 6.871 | 2.074 | 3.31× |

The recursive case contains two mutually referring structs per group. Subtype
inputs contain repeated 32-level hierarchies. Flat signatures exercise the common
non-GC path. These are isolated type-processing results, not application-wide
speedup estimates.

## Synthetic whole links

`scripts/bench-wasm-elements.py --workload types --count 100000` reuses the GC
fixture builder and the existing whole-link harness. Each object defines 100,000
groups plus one exported function returning 42. All types are parsed and interned,
including otherwise-unused types. These cases deliberately stress type processing.

CPU 24, one linker thread, warm filesystem, 31 randomized A/B/A elapsed samples
and three separate peak-RSS measurements. All outputs match byte-for-byte within
each case and execute successfully in Node. [Raw results](type-heavy.json).

| Case | Before ms | After ms | Repeated before ms | Speedup | Before / after RSS MiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| struct-types | 49.59 | 11.49 | 49.57 | 4.32× | 82.2 / 39.5 |
| recursive-types | 110.08 | 19.35 | 109.89 | 5.69× | 111.6 / 50.8 |
| subtypes | 59.07 | 16.97 | 59.09 | 3.48× | 85.7 / 43.6 |

## Captured applications

Eight final links (zlib, pulldown-cmark, ripgrep, Emscripten JSON; auto and one
thread). Warm filesystem, identical captured inputs, 51 randomized A/B/A elapsed
samples, 11 instruction-counter samples, three RSS samples. All eight outputs
are byte-identical and all 18 application runtime checks pass.
[Raw results](applications.json), [runtime checks](runtime-checks.json).

| Case | Candidate elapsed / before | Repeated before elapsed / before | Candidate instructions / before |
| --- | ---: | ---: | ---: |
| wasi-zlib-auto | 1.0002 | 1.0157 | 0.9760 |
| wasi-zlib-1 | 0.9753 | 1.0177 | 0.9749 |
| rust-pulldown-cmark-auto | 0.9477 | 0.9718 | 0.9859 |
| rust-pulldown-cmark-1 | 0.9902 | 0.9963 | 0.9853 |
| rust-ripgrep-auto | 0.9955 | 1.0091 | 0.9898 |
| rust-ripgrep-1 | 0.8169 | 0.8238 | 0.9877 |
| app-emscripten-json-32-native-auto | 1.0007 | 1.0074 | 0.9928 |
| app-emscripten-json-32-native-1 | 1.2452 | 0.9934 | 0.9927 |

Ordinary applications execute 0.7–2.5% fewer linker instructions. Elapsed results
are noisy: the apparent 18% ripgrep win also occurs in the unchanged control;
one-thread Emscripten has almost identical before/after p10 and p90 but a 25%
median slowdown. These outliers prompted a targeted CPU-24 recheck of those two
one-thread cases with 101 samples, 11 counters and three RSS samples:
[pinned recheck](pinned-recheck.json).

| Case | Candidate elapsed / before | Repeated before elapsed / before |
| --- | ---: | ---: |
| rust-ripgrep-1 | 0.9841 | 0.9997 |
| app-emscripten-json-32-native-1 | 1.0015 | 0.9977 |

The large apparent changes do not reproduce under pinning: ripgrep improves
about 1.6% and Emscripten is within 0.2%. The evidence supports reduced type
processing work and large synthetic type-heavy gains, not a large general
application elapsed-time improvement.

## Reproduction

```sh
cargo test -p bald-wasm-types
cargo bench -p bald-wasm-types --bench recursive --no-run
# Pin the emitted benchmark executable to an otherwise idle CPU.
taskset -c 24 target/release/deps/recursive-<hash>
cargo +nightly fuzz run wasm_recursive_types -- -max_total_time=90 -max_len=1024 -print_funcs=0
python3 scripts/bench-wasm-elements.py --workload types --count 100000 --samples 31 \
  --before /path/to/baseline --after /path/to/candidate --directory /tmp/type-heavy
python3 scripts/bench-wasm-final.py --capture-report /path/to/captures.json \
  --before /path/to/baseline --linker /path/to/candidate --directory /tmp/applications \
  --samples 51 --counters 11 --rss-samples 3
```
