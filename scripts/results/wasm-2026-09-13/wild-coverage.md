# Expanded WebAssembly comparison with Wild, 2026-09-13

**Yes: Wild beats Bald on supported workloads.** The previous competitive
matrix contained only one comparable Wild/zlib workload. Its clean sweep did
not establish comprehensive leadership over Wild; this expansion exposes
substantial losses, including real Rust applications.

Follow-up: [the relocation/code-writing round](wild-relocations.md) records
further progress, a rejected experiment, and remaining Wild losses.
[The first optimization round](wild-gap-optimizations.md) reduces
several gaps and identifies cross-linker CPU-state carryover in this host's
dynamic-governor measurements. Its new governor-controlled comparisons still
find substantial Wild wins; do not mix the two protocols' samples or ratios.

The normal-output screen gives current Wild a lower median in **19 of 38
conditions** (19 supported workloads, one and eight workers). This is a
descriptive screen, not a claim that every small difference is statistically
resolved. Four substantial gaps get separate 16-pair confirmations below.
Bald remains faster on several small-link, COMDAT, constructor, TLS and
shared-memory cases. There is no overall clean sweep in either direction.

## Independent confirmations

Six arms, 16 pairs per metric, eight workers. Bald/LLD use normal data merging;
the last column is the deliberately favorable stripped Bald control. Milliseconds:

| Workload | Bald | Wild dev | Wild 0.10.0 | LLD22 | LLD22+rpmalloc | Bald strip-all |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dense | 27.169 | 13.619 | 13.409 | 31.845 | 33.688 | 25.442 |
| pulldown-cmark | 20.624 | 13.990 | 17.675 | 34.522 | 33.588 | 19.515 |
| 16MiB live data | 39.438 | 28.296 | 32.421 | 37.134 | 39.422 | 39.214 |
| ripgrep | 99.055 | 39.329 | 45.562 | 109.972 | 107.216 | 95.697 |

Current Wild wins 16/16 elapsed pairs against normal and stripped Bald on
dense, pulldown-cmark and ripgrep. On 16MiB data it wins 15/16 against normal
Bald and 14/16 against stripped Bald. Median paired Wild/Bald ratios are
0.479, 0.652, 0.768 and 0.393 respectively. Ratios of medians need not equal
medians of paired ratios.

Dense, pulldown-cmark and ripgrep also execute fewer user instructions:
Bald/current Wild are 175.6M/100.1M, 94.7M/82.4M and 487.8M/222.4M.
The data case is different: 2.07M/2.92M instructions despite Wild's lower
latency. These measurements identify separate performance gaps; they do not
by themselves establish their implementation-level causes.

The data and ripgrep confirmation medians are slower for Wild than their
earlier screen medians. Both batches remain recorded; no favorable batch is
substituted for the confirmation. Small LLD/Bald differences, such as the
39.422/39.438ms tuned-data row, should not be described as resolved wins.

## Broad normal-output screen

Eight-worker rows below; one-worker rows and LLVM23 measurements are in the
raw records and `audit.json`. Eight samples per metric, not the confirmation
samples above. All numbers are milliseconds:

| Workload | Bald | Wild dev | Wild 0.10.0 | LLD22 | LLD22+rpmalloc |
| --- | ---: | ---: | ---: | ---: | ---: |
| Dense | 27.371 | 13.028 | 15.491 | 33.353 | 33.533 |
| Mostly dead | 29.644 | 14.218 | 27.504 | 60.343 | 55.450 |
| Many small | 16.701 | 14.499 | 14.532 | 25.705 | 32.532 |
| Debug-stripped | 31.540 | 12.310 | 13.419 | 40.305 | 42.411 |
| Rust collections | 8.214 | 5.895 | 8.434 | 17.742 | 17.413 |
| Data segments | 2.106 | 3.657 | 3.542 | 9.251 | 7.542 |
| COMDAT final | 4.405 | 5.645 | 6.752 | 13.273 | 12.687 |
| WASI zlib | 6.691 | 7.025 | 9.469 | 17.676 | 16.839 |
| pulldown-cmark | 20.740 | 12.256 | 16.024 | 35.151 | 33.487 |
| Tiny | 1.168 | 2.214 | 2.118 | 5.051 | 5.885 |
| 1MiB live data | 2.960 | 3.349 | 3.484 | 6.816 | 7.209 |
| 16MiB live data | 38.140 | 21.113 | 21.942 | 29.042 | 34.860 |
| Sparse archive | 6.640 | 6.374 | 7.517 | 22.489 | 25.186 |
| Dense archive | 25.963 | 12.539 | 14.402 | 22.220 | 32.192 |
| Function table | 5.072 | 4.753 | 4.514 | 9.655 | 10.402 |
| Constructors | 1.427 | 2.548 | 2.845 | 5.189 | 5.903 |
| Single-threaded TLS | 1.887 | 2.916 | unsupported | 6.155 | 7.114 |
| Shared memory | 1.205 | 2.361 | unsupported | 4.928 | 5.578 |
| ripgrep | 99.724 | 32.885 | 42.516 | 113.679 | 113.133 |

Across one/eight-worker normal-output rows, release Wild leads 17/34 eligible
medians; SDK and tuned SDK each lead 5/38 against Bald; LLVM23 leads 0/38.
In the separate unmerged-layout screen, current Wild leads 43/76 eligible
medians and release Wild 37/68. These denominators exclude Wild's rejected
commands and failed merged-output policy, rather than counting them as losses.

## Scope and fairness

All timings are native object/archive-to-core-wasm32 links on the same EPYC
9454P host as the earlier matrix. CPUs24–31, eight physical cores spanning two
L3 domains; governor remains `schedutil`. No compiler builds overlap timing.
Filesystem inputs are warm, outputs are fresh, and whole-process completion
includes teardown. Wild uses `--no-fork`. Compilation, runtime validation,
output hashing, instruction measurement and RSS measurement are outside the
elapsed-time samples. Instructions count user-space work across worker threads.

The initial screen has 21 workloads × four worker policies: 1, 2, 8 and
automatic (thread flags and Rayon environment removed, same CPU affinity).
Eight samples per metric, two warmups and two RSS samples; alternating arm
order. It explicitly requests no DWARF, no demangling, stack-first and unmerged
data. Wild 0.10.0 omits the unsupported unmerged-data option spelling; its
implementation already emits unmerged segments. Rejected links and outputs
that fail the runtime or requested output policy are **never timed as wins**.

Matching those flags is not enough to equate output work. Wild emits function
and global names but not Bald/LLD's data/table name maps; see its
[name-section builder](https://github.com/wild-linker/wild/blob/bfc64fd6da2812351e9b4047613cb2dbadcfa936/libwild/src/wasm.rs#L1816).
Garbage collection/layout also differ. For example, the dense unmerged output
is 894,002 bytes for Bald and 647,154 for current Wild, with the same code-section
payload size but different metadata and data retention. Runtime equivalence is
checked; byte-for-byte or metadata equivalence is **not** asserted.

Consequently a second screen gives Bald and LLD their **normal merged-data
defaults**, while Wild uses its supported unmerged layout. It also adds
`bald-strip-all`, removing all optional naming metadata—a deliberately favorable
control for Bald, not a metadata-equivalent arm. The major losses survive both
controls. These are final-link latency measurements, not an output-size,
memory-use or general compatibility sweep.

## Workload coverage

Most inputs reuse the existing persistent corpus and captured applications:

- Dense: eight objects, 16,000 live functions and their data/relocations.
- Mostly dead: eight objects, 32,000 defined functions, only short chains live.
- Many small: 256 objects, 8,192 live functions; also archive-dense and
  archive-sparse versions (the sparse root selects one of 255 members).
- Debug-stripped: the dense shape with DWARF inputs, explicitly removed from
  every accepted output.
- Rust collections: real std formatting, allocation, sorting and BTreeMap code.
- Rust pulldown-cmark 0.13.4: Markdown CLI; basic, large, extension and failure
  cases, including Unicode.
- Rust ripgrep 14.1.1, source `4649aa9700619f94cf9c66876e9549d83420e16c`:
  new retained final-link capture; regex/Unicode/stdin matching and no-match
  exit behavior. Cargo compilation is excluded from timing.
- WASI zlib: the previously accepted application and runtime fixture.
- COMDAT final link: two objects with 4,000 duplicate template definitions.
- Data segments: 512 explicitly unmerged segments, plus a merged-policy probe.
- New tiny, 1MiB/16MiB live-data, 4,096-entry indirect-function-table,
  512-constructor, 1,024-variable single-threaded TLS and shared-memory atomic
  fixtures. Independent expected values and Node module validation precede timing.
- Whole-archive is retained as an explicit compatibility probe.

Current Wild passes 19 workloads. Its whole-archive command is rejected, and
its merged-data probe fails the required segment-count check: the option is
accepted with a warning but merging is
[not implemented](https://github.com/wild-linker/wild/blob/bfc64fd6da2812351e9b4047613cb2dbadcfa936/libwild/src/args/wasm.rs#L483).
Release 0.10.0 additionally rejects the tested TLS/shared-memory commands, so
it passes 17 workloads. These are observed command/output-contract gaps, not
claims that all related programs are unsupported. No LTO, wasm64, dynamic
linking, cold disk-cache or multi-host coverage is implied.

## Tool identities

- Bald: the previously accepted optimized `guid-pgo-package`, native Rust
  binary SHA256 `90cdac94c4b350c317740ab14f5bcbc771143b66306c6f27639faad4bfe01d93`.
  No production linker source or global PGO profile is changed here.
- Wild development: `bfc64fd6da2812351e9b4047613cb2dbadcfa936`, including the new
  single-threaded TLS support; unmodified locked release build with the `wasm`
  feature and Rust1.97.1. No new Wild PGO training.
- Wild release: official Linux x86-64 GNU 0.10.0 binary.
- LLD: Emscripten LLVM22 SDK `wasm-ld`, also measured with rpmalloc preloaded
  into that same executable. Native WASI inputs use their existing sysroot;
  this LLD arm is explicitly the Emscripten executable, not the WASI SDK binary.
- LLVM23: the previously recorded September10 snapshot `069ef0e7cb36`, not a
  final LLVM23 release. Measured in both broad screens, not repeated in the
  final four-case confirmation.

## Reproduction and checks

The reusable [runner](../../bench-wasm-linkers.py) takes explicit per-arm
commands, input hashes and runtime checks. It does not guess replacement flags
or silently simplify failed commands. It reuses `wasm_measure.py`; there is no
new timing engine, production Python path or benchmark-trained linker change.
Five new runner tests and the existing measurement-gate test pass.

Scratch root: `/tmp/bald-wild-coverage.pFmPky`. `manifest.json` is the original
matched-layout sweep; `controls-manifest.json` enables Bald/LLD's default data
merging and adds the stripped Bald control. Exact commands, all raw samples,
output sizes/hashes, compatibility diagnostics, tool/input hashes and runtime
checks are retained in the accompanying records. All accepted measured outputs
match their arm's validated output hash; SDK/tuned-SDK outputs match; all
instruction counters run 100% of their enabled time.

- [Raw records and recipes](wild-records.tar.gz): all three completed campaigns,
  initial compatibility preflight, independent audit, preparation/capture
  scripts, build/test logs and upstream notices.
- [Captured inputs](https://github.com/kevinheavey/bald/blob/fc16800948cddf8e9fa167b141d95cf937d56dd5/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz): 443 object/archive/source/checker files,
  147,106,127 bytes before compression. Keep the accompanying notices from the
  records bundle. Linker/compiler/Node binaries are identified by hashes and
  versions, not redistributed in this input bundle.

Example rerun on this host (use a new output directory):

```sh
taskset -c 24-31 python3 scripts/bench-wasm-linkers.py \
  --manifest /tmp/bald-wild-coverage.pFmPky/controls-manifest.json \
  --directory /tmp/bald-wild-coverage.pFmPky/new-run \
  --readobj /usr/bin/llvm-readobj-18 --threads 1 8 --samples 8
```

The preparation/capture scripts reuse the recorded corpus; their absolute
paths describe this retained machine state. For another host, restore/remap
inputs and tool paths explicitly, retaining the recorded hashes and versions.
The new ripgrep capture was built from the pinned source with Rust1.97.1,
`cargo build --locked --release --target wasm32-wasip1 --bin rg -j 12`,
`CARGO_TARGET_DIR` pointing to this scratch root's `ripgrep-target`, and
`RUSTFLAGS='-C linker=/tmp/bald-wild-coverage.pFmPky/capture-rust.py -C strip=debuginfo'`.
The capture script is used only while compiling, never during timing.
The first sweep's verbose section records remain intact; subsequent runs use
compact section summaries and hashes of large checked stdout, with unchanged
timing logic. No slow samples are removed or replaced.
