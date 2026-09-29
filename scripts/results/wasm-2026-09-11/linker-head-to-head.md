# Wasm head-to-head: ordinary-link wins, LTO losses

Measured 2026-09-12. This is a short cross-linker survey, not the existing
0.5% regression gate and not evidence of a universal "world's fastest" claim.
The [competitor survey](wasm-linker-landscape.md) covers Wild, Zig and other
tools that should or should not enter this comparison.

## Scope and method

Bald was rebuilt from `c9650fb7` with the locked production release profile,
then copied to an immutable scratch executable. Its SHA-256 is
`a177783c84e662bdf347bd0a866e9cefdcd166d4b66ac2b226dbd5bea296c08a`.
This is the actual current build, not a saved candidate. No linker sources or
production benchmark code changed. The LTO backend is the existing clean SDK
LLVM 22 package, fingerprinted alongside its worker and libraries.

The original eight captured direct application links are reused: Emscripten
JSON/C++, Lua and zlib in wasm32/wasm64, plus WASI Lua and zlib. Two captured
partial-to-final inputs cover Lua32 and zlib64. Rust pulldown-cmark 0.13.4 is
recaptured once with Rust 1.97.1, copying transient objects and archives before
rustc removes them. Compilation is outside measurement. The separate C++
vector/iostream full/ThinLTO fixtures reuse captured bitcode. Rust's ordinary
row is not a measurement of linker-driven LTO.

AMD EPYC 9454P, Linux 6.8.0-85-generic, CPUs 24/25, two requested linker workers,
and two ThinLTO jobs are fixed. Input files are warm; outputs are recreated.
No persistent LTO cache is configured. Native thread/layout defaults not
explicitly overridden in captured commands remain each linker's defaults.
The filesystem is the scratch directory's ordinary local filesystem, not tmpfs.

The existing `scripts/wasm_measure.py` is reused via temporary orchestration:
three warmups per arm, six alternating-order instruction samples, six separate
alternating-order elapsed samples, and two separate RSS samples. No builds,
runtime tests or other profiling overlap timing. Counter coverage is 100%.
All six observations per arm remain; there is no outlier removal, sample
extension or acceptance claim. Ratios use the two sample medians.

Unlike the Rust regression runner, this helper permits different output bytes
between implementations. It verifies a stable hash within each arm on every
sample. Each arm's raw output is checked outside timing: Emscripten outputs
are postprocessed with the matching SDK and executed in Node 24; WASI fixtures
must print their expected success marker; Rust passes four exact/structured
output and failure-status checks. The LTO fixture must print `answer=42` and
exit successfully. Output size differences are recorded, not treated as
automatically invalid or as proof of equivalent metadata.

An initial C++ post-link check incorrectly requested `EXIT_RUNTIME=1` for the
captured `-lnoexit` inputs. Both linkers printed the correct answer and then
failed in the generated exit glue. Restoring the original no-exit setting
fixed both before timing; the initial preflight is retained in the bundle.

The helper times process launch through return from `subprocess.run`, including
startup and status reaping. This is deliberately labeled differently from the
corrected Rust runner's exit-observed boundary. It is suitable for these coarse
cross-linker screens, not a replacement calibration for a 0.5% budget. Compiler,
Binaryen/postprocessing and runtime execution are excluded. Worker processes
are included in LTO measurements. RSS is `/usr/bin/time`'s reported maximum,
not simultaneous aggregate memory across all processes.

## Installed SDK comparisons

Emscripten/Rust use SDK LLD 22.0.0 (`1cc84bcc08f7`); WASI uses SDK LLD 22.1.0
(`4434dabb6991`). These are real installed toolchain builds, not necessarily
the fastest possible LLD build configurations. All thirteen rows pass runtime
and per-arm output-hash checks. The six elapsed samples per arm have
non-overlapping ranges on every row; this still does not establish broad
workload coverage or formal acceptance bounds.

| Workload | Bald median ms | SDK LLD median ms | Interpretation |
| --- | ---: | ---: | --- |
| Emscripten JSON/C++32, direct | 39.49 | 47.14 | Bald 1.19x faster |
| Emscripten JSON/C++64, direct | 39.80 | 48.34 | Bald 1.21x faster |
| Emscripten Lua32, direct | 18.00 | 41.07 | Bald 2.28x faster |
| Emscripten Lua64, direct | 18.53 | 42.74 | Bald 2.31x faster |
| Emscripten zlib32, direct | 11.18 | 37.77 | Bald 3.38x faster |
| Emscripten zlib64, direct | 11.37 | 39.08 | Bald 3.44x faster |
| WASI Lua32, direct | 13.93 | 30.61 | Bald 2.20x faster |
| WASI zlib32, direct | 7.10 | 25.76 | Bald 3.63x faster |
| Lua32, captured partial-to-final | 6.04 | 7.57 | Bald 1.25x faster |
| zlib64, captured partial-to-final | 2.88 | 5.44 | Bald 1.89x faster |
| Rust pulldown-cmark, ordinary link | 24.94 | 32.55 | Bald 1.31x faster |
| C++ full LTO | 1369.89 | 1253.91 | Bald 9.25% slower |
| C++ ThinLTO | 1028.42 | 903.84 | Bald 13.78% slower |

Partial-to-final rows compare the same captured Bald-produced intermediate
object, not each linker's best end-to-end partial-link strategy. They exclude
the earlier partial link. Despite lower elapsed time, Bald executes 2.54x and
1.73x LLD's instructions on those two final-only rows. They are not evidence
that all algorithmic overhead is eliminated.

## Contemporary LLVM 23 comparison

The official LLVM apt repository supplies snapshot
`23.1.2~++20260910044232+069ef0e7cb36`, newer than the September 8 stable 23.1.1
release. Both `lld-23` and `libllvm23` were checksum-verified against the
repository index and extracted only in scratch. This is a distro snapshot,
not an assertion that it is LLVM's fastest build. The same library search
environment is supplied to both arms; the Bald LLVM 22 backend is unchanged.

An exact-command preflight passes WASI Lua, WASI zlib and Rust. The Emscripten
commands fail because LLVM 23 defaults to stack-first and rejects the captured
`--global-base=1024` below the requested stack size. An explicit
`--no-stack-first` restores their original layout. Bald already defaults to
data-first, but rejects that explicit negative flag, so it keeps its original
command. The failed preflights and this Bald driver-compatibility gap are
preserved, not hidden. Every adjusted Bald output matches its earlier raw hash.

Consequently, the contemporary comparison uses original commands for WASI/Rust
and one documented LLD-only layout flag for Emscripten. Rejected invocations
are not timed; these are not repeated samples of the same successful campaign.
The same six-sample method and runtime checks apply. LLVM 23 versus Bald's
LLVM 22 worker compares actual toolchains, not identical optimizer versions.

The LLVM 23 build is dynamically linked to its distro LLVM library; the
Emscripten SDK LLD embeds LLVM. Package/build differences and optimizer changes
are part of these observed toolchain results. A newer version is not
automatically the faster baseline, and these measurements do not isolate the
effect of the LLVM version alone.

| Workload | Bald median ms | LLVM 23 median ms |
| --- | ---: | ---: |
| Emscripten JSON/C++32, direct | 39.87 | 60.93 |
| Emscripten JSON/C++64, direct | 40.49 | 62.56 |
| Emscripten Lua32, direct | 18.07 | 52.09 |
| Emscripten Lua64, direct | 18.95 | 53.61 |
| Emscripten zlib32, direct | 11.28 | 51.32 |
| Emscripten zlib64, direct | 11.69 | 51.38 |
| WASI Lua32, direct | 14.05 | 29.60 |
| WASI zlib32, direct | 7.17 | 25.69 |
| Lua32, captured partial-to-final | 6.14 | 14.20 |
| zlib64, captured partial-to-final | 3.04 | 11.82 |
| Rust pulldown-cmark, ordinary link | 25.25 | 42.45 |
| C++ full LTO | 1370.39 | 1494.43 |
| C++ ThinLTO | 1027.38 | 1177.79 |

All thirteen eligible rows pass runtime and hash checks. Bald is faster in this
screen, including the two LTO cases. However, the earlier SDK LLVM 22 remains
the faster measured LTO competitor and still beats Bald by 9.25/13.78%.
Comparisons must not select the slower competitor build to conceal that gap.

## Wild: account for omitted work

The original WASI zlib invocation passes its runtime fixture on Wild 0.10.0
and development `ef1b7080fdcc`. Separate six-sample paired screens give:

| Pair | Bald ms | Wild ms | Output sizes, Bald / Wild |
| --- | ---: | ---: | ---: |
| Official 0.10.0 release | 6.91 | 6.77 | 308567 / 135426 |
| Current development | 6.93 | 6.09 | 308567 / 101064 |

These are **not equivalent-work speed wins** for Wild: its outputs omit all
six `.debug_*` sections that Bald and LLD preserve. Current Wild also has
different default stack placement and segment merging. It rejects the exact
commands on the other twelve cases; failures receive no timing rank.

A separate runtime-only workload explicitly requests no debug, stack-first
layout and unmerged data. Bald/LLD get `--strip-debug`; Wild already omits debug
and cannot parse that flag. All outputs are checked to contain no debug
sections and run successfully. This is an explicitly narrower contract, not a
silently weakened version of the original workload or regression gate.

| Pair | Bald ms | Other ms | Output sizes, Bald / Other |
| --- | ---: | ---: | ---: |
| Bald / SDK LLD | 6.004 | 25.143 | 100228 / 100491 |
| Bald / current Wild | 5.825 | 6.052 | 100228 / 101064 |

The second screen puts Bald and Wild in the same performance range, with a
small point-estimate advantage for Bald. Six samples on one application do not
establish a general winner. Wild remains a relevant native-link competitor.

## LTO diagnostic and next priority

Separate untimed Bald phase traces put about 101/98 ms in `wasm-inputs`,
21 ms in `wasm-lto-prepare`, and 1233/895 ms in the worker for full/ThinLTO.
The SDK's Wasm LLD driver rejects `--time-trace`, so there is no corresponding
LLD phase decomposition. The failed tracing request is not a timed sample.

A separate full-LTO user-cycle profile loses no samples. About 79.2% of
sampled cycles are LLVM inside the worker, 9.0% are worker libc, 5.2% LLVM
inside the parent, and 2.75% the Bald executable. Parent samples include
bitstream reads, hashing and allocation. These are sampled CPU proportions,
not wall-time phase fractions or proof of a single cause.

The approximately 120 ms of input/preparation work is a concrete lead given
the 116/125 ms SDK latency gaps. It does **not** prove the whole gap can be
removed: optimizer pipelines and output code differ. Next investigate the
parent's bitcode metadata/archive scan and worker handoff, reusing the existing
lazy-metadata and LTO tracing work. Do not repeat the already-shipped lazy
context change or remove full output validation to manufacture a win.

This survey covers selected optimized applications and one small LTO fixture,
not large application scaling, cold caches, many-core defaults, incremental
links, every debug mode or output-quality equivalence. It supports ordinary
link strengths and identifies real LTO work; it does not finish all Wasm
optimization or justify a worldwide superlative.

## Artifacts

The [reproduction bundle](linker-head-to-head-reproduction.tar.gz) preserves commands,
input/tool hashes, per-arm runtime checks, every sample, failures, section
inventories, tracing summaries and temporary orchestration. External captured
inputs and downloaded executables are not bundled. Original files and raw
perf data remain in `/tmp/bald-wasm-head-to-head.UooSFI`. No production Python
or Rust harness extension was needed.

`comparison.json` is the thirteen-row SDK result. The three successful
unmodified-command LLVM 23 rows are in `lld23-exact-screen.json`; the ten
Emscripten rows are in `lld23-explicit-stack-screen.json`. Failed layout-flag
preflights remain separate. `wild-screen.json` is the non-equivalent initial
debug-preserving request; `wild-release-profile.json` is the explicit shared
runtime subset. `zig-probe.json` is a compatibility failure, not a benchmark.
`profiles.json` contains diagnostic traces/cycle summaries, not timed samples.
