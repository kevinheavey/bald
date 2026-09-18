# DSO interfaces without wasmparser

Baseline: `03cc7c24`. Production Bald no longer depends on wasmparser or
wasm-encoder. Both remain development dependencies for differential oracles,
fixture validation and baseline benchmarks. This can be checked with
`cargo tree -p bald -e normal` and `cargo tree -p bald-wasm -e normal`.
No exact count of deletable vendored lines or cold-build speedup is claimed.

`bald-wasm-dso` now uses Bald's section iterator, binary reader, packed global
codec and recursive types. New interface helpers read imports (including both
compact encodings), exports, table/memory limits and tags. Export-kind values
no longer leak an upstream type into `bald-wasm-imports`.

The existing instruction scanner is shared with an initializer-skipping entry
point. Static dispatch separates the object-relocation policy from opaque DSO
encoding traversal; it introduces no user option or operand-stack validation.
DSO function bodies remain opaque to the linker. Initializers are scanned only
to find their end and check the same binary grammar as before. The DSO path
accepts the previous broader instruction/type grammar even where relocation
rewriting of those instructions is unsupported in objects.

Existing interface checks remain: section ordering and lengths, UTF-8 and name
limits, export-name uniqueness and namespace bounds, function/tag signature
checks, global type references, function/code counts and dylink metadata rules.
Memory/table limits keep the prior DSO parsing policy; runtime allocation and
execution checks are not duplicated by the linker. Empty compact import groups
retain their prior behavior, including unused shared/exact descriptors.

The DSO crate has 384 physical source lines and the shared instruction crate
499. All 348 first-party crates remain under the 1,000-line limit. No new crate
was necessary.

## Compatibility testing

The old production DSO reader is frozen in `tests/support/old.rs` and used only
by tests, fuzzing and benchmarks. Differential tests compare acceptance,
DSO recognition, exported names/kinds/type indices/packed globals/flags,
memory width and encoded type sections. Initializer comparisons also verify
exact consumed byte counts.

The tests cover compact imports, opaque types, limits and trailing bytes,
all opcode/prefix catalogues, mutated modules, 10,000 deterministic random
inputs and the existing DSO contract tests (including invalid function bodies
that the linker deliberately does not validate).

Fuzzing found two compatibility details, now permanent regressions: legacy
`try`/`delegate` can close a control frame before an initializer's first `end`;
and an exact heap operand accepts a full u32 index while packed reference types
and cast references retain the smaller index limit.

After those fixes, the DSO differential fuzzer passed 942,734 runs in 91 seconds.
The existing object-instruction differential fuzzer separately passed 1,963,378
runs in 61 seconds. The DSO target is included in the manual CI fuzz matrix.

Integration: 186 tests with 9 environment skips; GC: 46 tests each for wasm32 and
memory64; linker contracts: 5; malformed inputs: 2,694 with no failures. The
Emscripten dynamic-linking suite passes, including partial links, memory64/table64,
symbolic binding, dependencies, PIE and runtime paths. Strict Clippy, the Windows
cross-check, the locked fuzz manifest check and the crate-size check pass.

## Interface benchmark

Full `Library::parse`, including interface checks and constructing its result.
The baseline is the frozen production reader compiled alongside the replacement
in a release benchmark. CPU 24, four warmup pairs, 31 alternating samples. Each
sample averages 200 parses for the 16-global case or 20 parses for other cases.
[Raw samples](component.jsonl).

| Case | Records | Before µs | After µs | Speedup |
| --- | ---: | ---: | ---: | ---: |
| small-globals | 16 | 1.823 | 0.425 | 4.29× |
| globals | 1000 | 91.795 | 8.923 | 10.29× |
| extended-globals | 1000 | 2366.963 | 310.175 | 7.63× |
| tables | 1000 | 69.010 | 12.686 | 5.44× |
| compact-imports | 1000 | 18.561 | 11.718 | 1.58× |
| exports | 1000 | 229.864 | 208.746 | 1.10× |

Extended globals each contain 100 constant additions; tables have explicit
reference initializers. Compact imports share a function type. The export case
adds named function exports and includes the existing BTreeMap construction,
which limits its speedup. These are interface-processing measurements, not
whole-application speedup estimates.

## Shared scanner regression benchmark

The existing instruction-heavy fixture builder and harness were reused because
initializer skipping now shares the body scanner. CPU 24, one thread, 100,000
repeated instructions/patterns, 31 randomized A/B/A samples and three RSS samples.
Each output remains byte-identical and executes successfully in Node.
[Raw results](instruction-heavy.json).

| Case | Before ms | After ms | Repeated before ms |
| --- | ---: | ---: | ---: |
| scalar-body | 2.543 | 2.386 | 2.537 |
| control-body | 2.786 | 2.814 | 2.803 |
| simd-body | 3.232 | 3.202 | 3.214 |

These measurements show no material regression in the existing object scanner;
the small control/SIMD differences are close to repeated-baseline variation.

## Captured applications

Eight final links (zlib, pulldown-cmark, ripgrep, Emscripten JSON; auto and one
thread). Warm filesystem, identical captured inputs, 51 randomized A/B/A elapsed
samples, 11 instruction-counter samples and three RSS samples. All eight outputs
are byte-identical and all 18 application runtime checks pass.
[Raw results](applications.json), [runtime checks](runtime-checks.json).

| Case | Candidate elapsed / before | Repeated before elapsed / before | Candidate instructions / before |
| --- | ---: | ---: | ---: |
| wasi-zlib-auto | 1.0330 | 1.0346 | 0.9993 |
| wasi-zlib-1 | 1.0054 | 1.0017 | 0.9999 |
| rust-pulldown-cmark-auto | 0.9838 | 0.9613 | 1.0000 |
| rust-pulldown-cmark-1 | 1.0133 | 1.0078 | 1.0000 |
| rust-ripgrep-auto | 0.9994 | 0.9979 | 1.0022 |
| rust-ripgrep-1 | 0.9691 | 1.0004 | 1.0000 |
| app-emscripten-json-32-native-auto | 1.0199 | 1.0088 | 0.9999 |
| app-emscripten-json-32-native-1 | 0.8003 | 0.7365 | 1.0000 |

Application instruction counts stay within about 0.22% of baseline. The corpus
primarily exercises object linking, not large DSO interfaces, so it does not
show the component benchmark's large gains. Elapsed measurements are noisy:
for example, the apparent 20% one-thread Emscripten improvement is exceeded by
the unchanged control's 26% improvement. No general application elapsed-time
speedup is claimed.

## Reproduction

```sh
cargo test -p bald-wasm-dso -p bald-wasm-instructions
cargo bench -p bald-wasm-dso --bench interface --no-run
# Pin the emitted benchmark executable to an otherwise idle CPU.
taskset -c 24 target/release/deps/interface-<hash>
cargo +nightly fuzz run wasm_dso -- -max_total_time=90 -max_len=1024 -print_funcs=0
python3 scripts/bench-wasm-elements.py --workload instructions --count 100000 --samples 31 \
  --before /path/to/baseline --after /path/to/candidate --directory /tmp/instruction-heavy
python3 scripts/bench-wasm-final.py --capture-report /path/to/captures.json \
  --before /path/to/baseline --linker /path/to/candidate --directory /tmp/applications \
  --samples 51 --counters 11 --rss-samples 3
```
