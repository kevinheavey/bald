# Benchmarks

How Bald is measured, and the current results. Raw benchmark evidence stays
outside Git.

The README's cold-link table cites one benchmark per format:

| Format | README benchmark | Runner | Threads |
| --- | --- | --- | --- |
| ELF | [ELF Linux application links](#elf-linux-application-links), all 21 workloads | `scripts/bench-large-cpp.py` | Each linker's default |
| Mach-O | [Mach-O](#mach-o) | `scripts/bench-macho-captures.py` | Each linker's default |
| PE/COFF | [PE/COFF (Windows)](#pecoff-windows) | `scripts/bench-windows-apps.py` | Each linker's default |
| WebAssembly | [WebAssembly and many-core](#webassembly-and-many-core) | `scripts/bench-wasm-scorecard.py` | 8 |

The [ELF canonical scorecard](#elf-canonical-scorecard)
(`scripts/bench-scorecard.py`) is not the README's ELF headline. The README
has cited the application links since 2026-12-02. The scorecard is a fixed
regression and comparison matrix: every linker runs at four threads, with
1-thread, all-CPU and default-thread rows on six workloads. Its "headline"
means the 4-thread rows of that matrix. Run it from the repository root
with:

```sh
uv run --script scripts/bench-scorecard.py
```

It takes no workload, linker, run-count or thread-count options; a score is
comparable only when the complete fixed matrix runs. It rebuilds Bald from the
measured tree and builds Wild and Mold, all as plain release builds (no PGO
for any linker). Results recorded before 2026-10-09 compared PGO builds and are
not comparable.

## Links of PGO-instrumented inputs

On Linux, run this benchmark with a release Bald binary, Clang and its
profiling runtime, and a matching `llvm-profdata`.

```sh
uv run --script scripts/bench-pgo-instrumentation.py \
  --bald target/release/bald --reference-lld ld.lld --rounds 12 \
  --output-dir /tmp/bald-pgo-links
```

The benchmark generates the same C workload as plain, Clang front-end PGO,
and Clang IR PGO objects. It measures fresh links with warm inputs, with
section GC on and off. Both linkers use `-z nostart-stop-gc` so references to
section boundary symbols retain the same profile sections. The harness runs
the executables and checks that Bald and LLD emit identical profile counters.
Omit `--reference-lld` to measure Bald alone.

Compilation and profile collection happen outside the timed samples. The new
output directory contains the commands, paired timings, and file sizes in
`results.json`. The report measures instrumentation overhead against each
linker's own plain inputs and compares those multipliers when LLD is enabled.

## Cargo workspace rebuilds on Linux

Run `scripts/bench-cargo-workspace.py target/release/bald --jobs 4` with
Cargo, rustc, Clang, GNU date and strip on PATH. The harness generates an
offline workspace with a shared library and 16 integration-test executables.
It builds from scratch, edits one target twice, then edits the shared library
twice. Each job count starts with an empty target directory and linker cache.
The run uses one CPU first, then the requested number of CPUs and Cargo jobs.

The TSV reports the number of driver invocations, elapsed time from Cargo
launch to the last link, elapsed time through process teardown, and total
child CPU seconds. These measurements include compilation. Outside the timed
interval the harness checks every executable's result after each edit. It
also exercises link-then-rename, strip-in-place and delete-before-link with
successive edits. Use `--targets` to change the fan-out, and
`--linker-threads N` to pass `--threads=N` to the measured linker.

## Cargo test link waves, linkers only

`scripts/bench-cargo-test.py capture` builds a real workspace's test
binaries from scratch and after each of a few code edits, recording every
link; `run` replays each state's links as Cargo ran them, `--jobs` at a time,
for each linker, with no compilation in the timing. State s0 is a clean (CI)
build, later states edits. Writes are flushed between states, as compiling
between link waves lets them be: without that, an edit's links measured two
to four times slower on nushell. 2026-12-08 on 96 CPUs: nushell's 64 test
binaries (0.2-4 GB), clean build Bald 5.9-8.2 s and Mold 3 7.3-7.7 s, first
edit 5.4-6.9 s and 5.0-5.3 s, later edits 0.8-2.1 s and 4.8-5.2 s; tokio's
190 on 8 CPUs, clean 2.97 s and 3.91 s, edits 1.57 s and 3.56 s.

## Development iteration

Use a short, targeted comparison while changing code. With frozen baseline
and candidate binaries:

```sh
uv run --script scripts/bench-article.py \
  --control /tmp/base/ld.lld --candidate /tmp/candidate/ld.lld \
  --workloads chrome-release-x86_64 --name iteration \
  --input-root /home/user/reference/mold-readme-21882261/bench \
  --output-dir /tmp/bald-iteration
```

For already prepared scorecard inputs:

```sh
uv run --script scripts/bench-scorecard-dev.py \
  --control /tmp/base/bald --candidate target/release/bald \
  --workloads shared-dso,musl --rival mold \
  --output-dir /tmp/bald-scorecard-iteration
```

Both default to three paired rounds and check outputs; use a new output
directory each time (`--threads 0` selects automatic width).

| Purpose | Workloads | Output/fork modes | Paired rounds | Arms |
|---|---|---|---:|---|
| Edit loop | One affected workload and one guard | One relevant combination | 3 | Baseline and candidate |
| Broader development sweep | All 21 README workloads | One common combination, normally fresh/fork | 3 | Baseline and candidate, or one rival |
| Qualification | Full declared matrix | All required combinations | Measurement contract below | Declared competitors |

Short runs guide development; they do not establish a ranking. Do not
escalate a noisy development result into hundreds of observations to obtain a
passing bound: report it as inconclusive and move on or investigate the
mechanism. Qualification and large A/A studies need an explicit request.

`bench-article.py` uses the captured driver selection (`--bald-flavor auto`)
and passes `--no-gc-sections` before the captured response file for every arm,
since Wild enables GC by default. `--icf=all` captures require a functional
folding probe from every linker first; one that accepts the flag without
folding is ineligible. `--control-linker mold|wild` sets a rival control;
`--allow-layout-change` accepts rival layouts while keeping runtime, export
and determinism checks.

## Measurement contract

This covers ELF qualification; other runners' methods are in their runbooks
under [scripts/](../scripts/README.md).

- Invoke each linker directly through a small ready/go launcher prepared
  before the clock starts (`bench_exec.launch`). Replacing an inherited Python
  driver image inside the sample adds driver-heap-dependent work.
- Cold links use a fresh output and `BALD_CACHE=0`. Warm relinks are a
  separate capability and never appear in a cold-link comparison.
- Bald links without its default incremental layout unless a command asks
  for `--incremental`, since no rival has one.
- Headline links read warm inputs. Any change to input mapping, advice,
  readahead or read-versus-map policy must also be timed with uncached inputs
  (`scripts/bench-cold-inputs.py`); warm harnesses once hid a 5.5x cold
  regression.
- Write outputs to a disk-backed filesystem (ext4 on the reference hosts).
  tmpfs hides the filesystem work linkers differ on, and switching from ext4
  to tmpfs alone reversed some rankings; it is only a development diagnostic.
- Do not time on a nearly full disk: at 94% full, fresh-output writes on the
  i9 slowed 20-40%. The harnesses refuse to run with less than 10% or 20 GiB
  free after the output is written.
- Match fork mode across arms.
- Wall, CPU, completion and memory accounting start at the same pre-exec
  boundary. Caller wall stops when the linker parent exits; completion and
  process-tree resources continue until descendants drain.
- Content-address every file an untimed provenance link opens and reject
  inputs that change during the suite.
- Remove ambient linker, allocator, Rayon, compiler and loader tuning from all
  arms. Record host, toolchain, affinity, cgroup controls, hashes, load and
  arm order. Do not measure while compilers run.
- Execute every executable output; load and call shared-library outputs. Say
  so when verification is structural only.
- Report the geometric mean of paired ratios, `exp(mean(log(B/A)))`, over
  order-balanced rounds, with a Student-t interval on the log ratios
  (`scripts/bench_stats.py`).
- A verdict needs the interval to clear a 1% margin: a win lies wholly above
  1.01, a loss wholly below 0.99, parity wholly inside, anything else is
  inconclusive.
- The large-C++ runner and scorecard may stop after round 4 only on a 99.5%
  interval and after round 8 on a 99% one; the final verdict uses 96.5%.
  Alternatively predeclare `bench-large-cpp.py --fixed-rounds N` (even, at
  least 12) with one final 95% interval. Never extend a failed run.
- Suite-wide claims use Holm-adjusted verdicts across all comparisons
  (`family_verdict`) at a 5% family-wise error rate, with win/loss directions
  in one joint family.
- Qualification includes A/A controls (Bald against a byte-identical copy). A
  control reporting a win or loss warrants investigation; do not increase the
  count to obtain a passing verdict. `all_wins` requires A/A parity and
  family-adjusted wins.
- `--isolate-rival-failures` keeps a failing rival unqualified (never a win)
  while the other arms are timed.
- Time no link while other processes keep more than one CPU busy. Where a wide
  rival's link leaves clocks down for the next (the i9 after Mold's ClickHouse
  links), `--settle SECONDS` pauses before each link for as long as the
  previous one ran, up to the cap.
- A published large-C++ result must hold in two independent sessions on the
  reference host, ideally one after a reboot: one session's intervals
  understate the uncertainty (19 of 84 first-session estimates lay outside the
  second session's interval, up to 29% for one case). `scripts/bench-qualify.sh`
  runs a host's share (`SESSIONS=2` for publication).
- The suites time one ordinary link of each program. `scripts/bench-elf-options.py`
  times what they leave out: single options, `-r` and GNU mode, each beside the
  same arm's plain link. `bench-qualify.sh` ends with it (`OPTIONS=0` skips it;
  `OPTIONS_BASE=OLD` compares with an earlier build). A new option with work of
  its own belongs in its list.
- The i9 excludes TensorFlow debug: its reused-output links are swap-bound
  there, which measures the host.
- Keep non-LTO, ThinLTO, full-LTO and unknown-LTO populations separate.
- Report per-case losses, and reused-output full links separately from cached
  relinks.
- Inputs used for PGO training are regression cases, not evidence of
  generalization.
- Do not mix results across report schemas, launcher boundaries, or PGO and
  plain builds.

Memory uses cgroup `memory.peak` when available; the fallback is sampled
aggregate RSS, which can miss transients and double-count shared pages.

No single corpus establishes a ranking: broad claims need the
captured-application corpus and the large-C++ corpus together.

## Current results

These snapshots identify the measured workloads and hosts. The PE/COFF,
Mach-O and WebAssembly results use the measurement methods in their sections.

### ELF canonical scorecard

Every linker runs at four threads over 20 workloads: six PGO-trained and
fourteen held out. The held-out set gained the Rust compiler's
`librustc_driver.so` link (`rustc-driver`) on 2026-12-04, and Zed's debug
executable (`zed-debug`: 10k objects, 2M GOT references, 1.4 GiB output),
Bevy's `dynamic_linking` library (`bevy-dylib`: 806k exports, a 204 MB
version script, 2.4 GiB output) and Mold's own debug executable
(`mold-debug`) on 2026-12-05.
Every row is a cold full link to a fresh output on the checkout's
disk, `BALD_CACHE=0`, warm inputs. There is no incremental comparison because
no rival has a compatible incremental mode. `w6-nogc` and `w8-gc` link
[`perf/workloads/llvm-driver.cpp`](../perf/workloads/llvm-driver.cpp) against
LLVM's static libraries.

The first complete run of all 20 workloads was at `3e7b6e9bef`
(2026-12-13), against Wild `d64f658cb6` and Mold `331ac66366`, on the
96-CPU EPYC 9454P with ext4. The host was idle, with about 1,900 free 2 MiB
blocks. The family-wise calculation establishes 22 wins and no losses among
the 40 headline comparisons. Bald's interval lies wholly above 1 in 38 of
the 40. The exception is `cxx-thinlto`, which it loses to both rivals:
611 ms, against 597 ms for Wild (0.975 [0.964, 0.986]) and 582 ms for Mold
(0.958 [0.940, 0.977]). That link is almost all ThinLTO backend work, and
Bald used slightly less CPU than either rival.

| Population | Wild/Bald | Mold/Bald |
| --- | ---: | ---: |
| Trained (6) | 1.460 [1.445, 1.475] | 1.343 [1.320, 1.366] |
| Held out (14) | 1.414 [1.400, 1.427] | 1.380 [1.367, 1.392] |

| Workload | Bald (4 threads) | Wild/Bald | Mold/Bald |
| --- | ---: | ---: | ---: |
| `rustc-driver` | 162 ms | 1.510 | 1.701 |
| `zed-debug` | 1,439 ms | 1.529 | 1.854 |
| `bevy-dylib` | 2,275 ms | 1.462 | 1.775 |
| `mold-debug` | 399 ms | 1.429 | 1.186 |
| `cxx-fulllto` | 3,192 ms | 1.187 | 1.146 |
| `cxx-thinlto` | 611 ms | 0.975 | 0.958 |

At each linker's default thread count, Bald won all 12 comparisons on the
six scaling workloads: Wild/Bald 1.44 to 2.21, Mold/Bald 1.76 to 2.89. At
96 threads, Wild/Bald was 2.95 to 4.92 and Mold/Bald 3.48 to 5.07. At one
thread Bald loses `archive-100` to both rivals: 8.05 ms against 7.61 ms for
Wild (0.947 [0.905, 0.991]) and 7.40 ms for Mold (0.929 [0.900, 0.959]).
`cxx-release` is level with Mold (1.006 [0.966, 1.049]). Bald's peak memory
is above both rivals' on the large rows: 7.0 GiB against 6.0 (Wild) and 6.8
(Mold) on `zed-debug`, and 10.4 GiB against 8.7 and 9.0 on `bevy-dylib`.
Intervals here are the scorecard's 96.5% intervals.

Earlier results:

EPYC 9V74 cloud host (five visible CPUs, four-CPU quota, 16 GiB, disk-backed
OverlayFS), plain builds, 2026-10-17: 28 individual wins, zero losses; the
joint suite calculation establishes 10 wins, zero losses, 18 not established.

| Population | Wild/Bald | Mold/Bald |
| --- | ---: | ---: |
| Trained (6) | 1.683 [1.594, 1.765] | 2.036 [1.912, 2.159] |
| Held out (8) | 1.584 [1.513, 1.674] | 1.966 [1.898, 2.035] |

Equal-workload geomeans with 95% intervals. On a 32-vCPU Neoverse-N1 host
(2026-10-11, plain builds) Bald won 27 of 28, losing 2.9% to Wild on `w8-gc`.
Bald's peak memory is above Wild's on most rows and below Mold's on every row.

The first full run with `rustc-driver`, at `f1d9340943` on a 96-CPU EPYC 9454P
with ext4 (2026-12-04), had Bald ahead in all 30 headline comparisons; the
family-wise calculation establishes 15 wins and no losses. Its rows:

| Threads | Bald | Wild/Bald | Mold/Bald |
| --- | ---: | ---: | ---: |
| 1 | 556 ms | 1.353 [1.337, 1.369] | 1.293 [1.277, 1.310] |
| 4 | 245 ms | 1.193 [1.129, 1.261] | 1.257 [1.186, 1.333] |
| 96 | 184 ms | 1.551 [1.285, 1.871] | 1.961 [1.636, 2.349] |

Bald's peak memory on this row, 911 MiB, is above Mold's (711 MiB) and
Wild's (568 MiB). The whole held-out set: Wild/Bald 1.468 [1.444, 1.494],
Mold/Bald 1.328 [1.307, 1.352].

### ELF Linux application links

On 2026-12-13, `scripts/bench-large-cpp.py` compared Bald `021e02c5df` with
Mold `331ac66366` on the 21 workloads of the Mold README corpus, on the
96-CPU EPYC 9454P. Each workload used 12 paired rounds with fresh outputs on
ext4, warm inputs, fork mode, each linker's default thread count, and Bald's
cache disabled. The family-wise calculation establishes 21 wins and no
losses. The README's **1.60×** is the equal-workload geometric mean over
all 21; the seven rows it quoted before 2026-12-13 (marked old README) give
1.64×. Times are medians.

| Workload | Bald | Mold | Mold/Bald |
| --- | ---: | ---: | ---: |
| Blender debug | 1,093 ms | 1,716 ms | 1.58× |
| Blender release | 140 ms | 290 ms | 2.06× |
| Clang debug (old README) | 1,749 ms | 2,592 ms | 1.49× |
| Clang release (old README) | 117 ms | 210 ms | 1.81× |
| ClickHouse debug | 2,425 ms | 3,326 ms | 1.36× |
| ClickHouse release (old README) | 555 ms | 882 ms | 1.59× |
| Firefox debug (old README) | 1,097 ms | 1,746 ms | 1.61× |
| Firefox release (old README) | 152 ms | 318 ms | 2.06× |
| Godot debug | 459 ms | 774 ms | 1.68× |
| Godot release (old README) | 91 ms | 162 ms | 1.81× |
| libmergedlo.so debug | 405 ms | 838 ms | 2.14× |
| libmergedlo.so release | 161 ms | 263 ms | 1.62× |
| PyTorch debug | 1,536 ms | 2,143 ms | 1.41× |
| PyTorch release | 163 ms | 273 ms | 1.70× |
| TensorFlow debug | 4,398 ms | 6,324 ms | 1.45× |
| TensorFlow release | 401 ms | 820 ms | 2.05× |
| Chrome x86-64 debug | 2,378 ms | 3,277 ms | 1.38× |
| Chrome arm64 debug | 2,539 ms | 3,565 ms | 1.40× |
| Chrome x86-64 release (old README) | 658 ms | 813 ms | 1.23× |
| Chrome arm64 release | 822 ms | 913 ms | 1.11× |
| Firefox arm64 debug | 1,137 ms | 1,821 ms | 1.62× |

A run at `3e7b6e9bef` earlier the same day had 1.67× on the seven rows but
1.46× over all 21. Blender release (1.12×) and libmergedlo.so release
(1.04×) had regressed since `f137291802` (2026-12-08), which replaced the
output file prepared during loading whenever the size estimate was twice
the image. `021e02c5df` requires 16 times.

On 2026-12-03, at `bf090fac41`, the seven rows gave 1.56× and all 21 gave
1.52×.

### auld and yauld

On 2026-12-31 I compared the [two sets of ELF links](https://maskray.me/blog/should-auld-lld-be-forgot/#benchmarks)
on Linux 6.8 with a Ryzen 9 7950X3D. The article used an i7-14700K.
The three commits after `e11b8234a6` through `2aeeffb447` changed
only the corpus tools. Both revisions have the same linker and build inputs.
The [Mold README captures](https://zenodo.org/records/21882261) have
the same names as the article's inputs. The article gives no input hashes.

At eight threads auld and yauld were faster than both Bald builds
on all four links. The patch beat the base in all 16 pairs.
The [ELF changes](performance-notes.md#learning-from-auld-and-yauld)
saved 7.46% at eight threads and 2.92% at 16 threads, by geometric
mean of paired time ratios. At 16 threads, Godot debug with
`--no-fork` was the one case where Bald had the lowest median.
Clang at 16 threads was level within the precision of the test.

Across the four eight-thread workloads auld used 18.28% less time
than patched Bald and yauld used 28.45% less. Including the time
until the last helper exited narrows those gaps to 5.00% and 13.97%.

Medians in milliseconds to parent exit. The last column gives the paired
time saved relative to the stock build with a pointwise 95% Student-t
interval on the log ratios. Ratios of the rounded medians can give
different percentages. Four rounds per row limit the precision.

| Workload | Threads | Bald `e11b8234a6` | Patched | auld | yauld | Paired time saved [95% CI] |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Clang release | 8 | 108.0 | 101.1 | 76.5 | **62.2** | 8.01% [0.65, 14.83] |
| Godot debug | 8 | 572.0 | 528.0 | 465.7 | **404.0** | 8.44% [4.62, 12.11] |
| Chromium x86-64 | 8 | 1,111.7 | 1,038.3 | 842.5 | **742.0** | 6.51% [4.70, 8.29] |
| Chromium AArch64 | 8 | 1,384.5 | 1,286.4 | 1,060.2 | **970.4** | 6.85% [6.20, 7.51] |
| Clang release | 1 | 470.4 | 465.3 | 415.3 | **237.3** | 1.10% [0.78, 1.43] |
| Clang release | 16 | 113.1 | 113.1 | 96.3 | **90.8** | −0.47% [−2.51, 1.52] |
| Godot debug | 16 | 580.2 | **563.1** | 624.1 | 589.9 | 2.97% [0.69, 5.20] |
| Chromium x86-64 | 16 | 1,112.8 | 1,066.3 | 949.5 | **896.3** | 4.22% [3.42, 5.01] |
| Chromium AArch64 | 16 | 1,380.3 | 1,315.6 | 1,166.0 | **1,105.1** | 4.89% [3.33, 6.42] |

The eight-thread runs used CPUs 8–15, one per core on the 32 MiB L3
chiplet. Each round included both Bald builds, auld `8dd11aa` and yauld
`9d91d52`. The 16-thread runs included their siblings on CPUs 24–31.
Single-thread Clang used CPU 10. The 16-thread and single-thread runs
used `--no-fork`, auld `49b6d41` (same tree as `cccfb01`) and yauld
`9b07ac2`. Both C++ linkers used Clang 23 with CMake Release. The
auld plugin built against LLVM 24 handled the Arm64 capture's
`-mllvm`. Both Bald builds used Rust 1.100.0 and the release profile.

The [timer](https://github.com/MaskRay/auld/blob/49b6d418eb7c0ab54016420e386beb2bc8b428e0/tools/bench.py)
ran one link at a time with warm inputs and a fresh tmpfs output,
waiting for helpers after recording parent exit. After one warmup
per executable, each linker occupied each position once
per workload and followed each other linker once within the rounds.
Use `scripts/prepare-large-cpp-corpus.py` to prepare `clang-release`,
`godot-debug`, `chrome-release-x86_64` and `chrome-release-arm64`.
From each capture directory, with `BALD_CACHE=0` and
`BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL=0`, the eight-thread command was

```sh
taskset -c 8-15 "$linker" @rsp --threads=8 -o "$tmpfs/link" --build-id=none
```

Remove the output between links. Content and mode matched on all 21
captures and 12 extra links with ICF forced to safe or all when comparing
the two Bald builds. The synthetic checks exercised folding groups and
their representatives, including sections referenced from other objects.

### Rust compiler (ELF)

On 2026-12-04, Bald at `7083d662e7` and Mold 3.0.0 (`331ac66366`) replayed
the optimized stage 1 `librustc_driver.so` link from upstream Rust 1.100.0
(`0ef1bc386`) on an EPYC 9454P with ext4. Each setting used 20
order-balanced pairs with warm inputs, fresh outputs, default fork behavior,
and Bald's cache and incremental layout disabled. Times are medians to
linker parent exit. Intervals are 95% confidence intervals on the paired
Mold/Bald time ratio.

| Threads | Bald | Mold | Mold/Bald |
|---|---:|---:|---:|
| 4 each | 274 ms | 313 ms | 1.169 [1.114, 1.227] |
| Linker defaults | 211 ms | 265 ms | 1.270 [1.208, 1.335] |

Both linkers opened the same 275 files (567 MiB), including the shared LLVM
library. Bald produced a 146.2 MiB driver and Mold produced a 148.7 MiB
driver. Both matched the original driver's 22,729 exported symbols. The
compiler loaded each replayed driver and compiled a program that ran
successfully.

The same day, before the changes `f3f3521781` to `7083d662e7`, the 4-thread
ratio was 0.743 [0.724, 0.763] and the default-thread ratio 0.755
[0.726, 0.784]. Against that earlier Bald (`281eb1aba4`), current Bald linked
the driver 1.83x faster and ripgrep's debug build with
`--compress-debug-sections=zlib` 2.2x faster, while the 144 captured
application links (geomean 0.998 [0.991, 1.006] non-LTO), the large C++
release and debug builds, and the instruction gate were unchanged.

On 2026-12-05, `103232eafc` prepared the output during input loading for
links whose leading inputs are heavy and whose trailing ones are light. This is
the driver's shape: its own codegen units come first, its crate rlibs last.
The same replay was run twice for this commit and twice for its parent,
interleaved. Memory was compacted first: with no free 2 MiB blocks, Mold's
default-thread median drifted from 265 ms to 314 ms between runs.

| Threads | Bald | Mold | Mold/Bald | Parent's Mold/Bald |
|---|---:|---:|---:|---:|
| 4 each | 237, 241 ms | 310, 306 ms | 1.293 [1.252, 1.335], 1.290 [1.264, 1.317] | 1.179, 1.160 |
| Linker defaults | 151, 156 ms | 274, 271 ms | 1.871 [1.789, 1.955], 1.797 [1.735, 1.861] | 1.282, 1.301 |

The preparation runs on up to 16 helper threads, outside the
`--threads` worker limit. At `--threads=4` this Bald averaged 8.0 busy CPUs
on the driver link, against 3.9 for its parent, 3.5 for Mold and 3.4 for
Wild (`perf stat` task-clock over wall time). Pinned to four CPUs with
`taskset -c 0-3` (20 pairs), Mold/Bald was 1.274 [1.256, 1.292], against
1.204 [1.182, 1.227] for the parent, and the change was 1.041
[1.019, 1.063] times faster.

Since 2026-12-05, an explicit `--threads=N` (or `BALD_THREADS`) also bounds
these helpers, to N/4 and none below four workers, so a 4-thread Bald uses
3.9-4.2 CPUs like its rivals. With it, at 4 threads on the EPYC (10 pairs),
Mold/Bald was 1.43 on the driver, 1.65 on `zed-debug`, 1.57 on
`bevy-dylib`, 1.42 on Clang release, 1.27 on Firefox release and 1.40 on
Chrome release; Wild/Bald was 1.20 to 1.66 on the same rows and `w6`/`w10`.
Scorecard 4-thread and 1-thread results recorded before that date include
the extra helper CPUs.

In a paired A/B against its parent commit, the change made the driver link 1.50
[1.44, 1.57] times faster at default threads and 1.20 [1.13, 1.28] times
faster at 4 threads. The gate workloads, the large C++ release and debug
builds, and the 144 captured application links are unchanged; none of them
takes the new route.

At `da3d7d83ce` (2026-12-05), with helpers inside the `--threads` limit,
two replays of 20 pairs gave Mold/Bald 1.502 [1.478, 1.526] and 1.506
[1.460, 1.554] at 4 threads (Bald 203-207 ms, Mold 310-313 ms), and 1.985
[1.936, 2.037] and 1.984 [1.910, 2.060] at linker defaults (Bald 127-128 ms,
Mold 255-257 ms). The rise over the table above is the host, not the code:
these runs had over a thousand free 2 MiB blocks against at most about 200
before, and `103232eafc` itself measured 1.46-1.47 and 2.03-2.08 alongside
them. Bald's arenas use huge pages when they are free; Mold's times moved
little. Expect about 1.3 and 1.8 on a fragmented host, 1.5 and 2.0 with free
huge pages.

See the [capture and replay instructions](../scripts/README.md#rust-compiler-link).

### Captured applications

144 final links from 133 projects (135 non-LTO, nine full-LTO), primarily an
acceptance gate. 2026-10-09, EPYC devbox, ext4, PGO builds of all linkers,
Holm-adjusted across 288 comparisons:

| Rival | Wins | Losses | Inconclusive | Unavailable | Non-LTO `rival/Bald` | Full-LTO |
|---|---:|---:|---:|---:|---:|---:|
| Mold | 140 | 0 | 4 | 0 | 2.140 | 1.062 |
| Wild | 142 | 0 | 1 | 1 | 2.838 | 1.076 |

The inconclusive rows are full-LTO links dominated by the compiler backend.

### Large C++ (Mold README corpus)

- Linux ARM host, plain builds, all 84 cases: 83 Mold wins, zero losses, one
  not established, Mold/Bald **1.410**.
- EPYC 9454P (PGO builds, 2026-10-09, earlier statistics): 84 of 84 in two
  sessions, 1.673 and 1.632. i9-14900K (2026-10-07): 79 of 80, 1.295.
- 2026-10-18 integrated-main Ryzen matrix (plain): 14 Bald wins, one Mold win
  (Chrome ARM debug reuse/fork), 69 not established.

Runs against an earlier Mold release, which misplaced a `chrome-debug-arm64`
branch, compared against wrong output.

### PE/COFF (Windows)

Mold 3.1.0 (2026-12-24) added a PE linker, which is not in these tables. It has
not been timed on Windows; on a Linux host it was 1.7-1.9x faster than Bald on
Godot and Debug Clang ([performance notes](performance-notes.md#mold-310-against-bald-elf-and-pe-i9-14900k-linux-617-2026-12-24)).

All sixteen captured applications, 2026-12-13, Bald 7037658b15, AMD EPYC 9254
(24 cores, 48 threads, Windows Server 2025): `scripts/bench-windows-apps.py
--include-lld --rounds 8`, fresh full links with full PDBs, `BALD_CACHE=0`,
warm inputs, position- and predecessor-balanced order; paired median ratios
over Bald with 95% bootstrap intervals. All 576 samples (every arm's
outputs) passed the runtime and LLDB checks. RAD's large-page mode varied
widely between rounds in this run (see its intervals).

| Program | Bald | RAD/Bald | RAD large pages/Bald | LLD/Bald |
|---|---:|---:|---:|---:|
| SQLite 3.50.4 | 27.4 ms | 2.80 [2.76, 2.86] | 5.17 [4.75, 5.68] | 2.96 [2.92, 2.97] |
| ripgrep 15.1.0 | 70.8 ms | 2.33 [2.31, 2.35] | 4.02 [3.78, 4.63] | 2.95 [2.92, 3.00] |
| Godot 4.4.1 | 0.602 s | 2.26 [2.21, 2.29] | 4.07 [2.46, 6.09] | 4.57 [4.54, 4.64] |
| Clang 22.1.8 | 0.533 s | 2.71 [2.68, 2.76] | 6.42 [2.71, 7.97] | 4.56 [4.46, 4.65] |
| LLD 22.1.8 | 0.348 s | 2.54 [2.51, 2.62] | 4.26 [2.34, 4.75] | 4.23 [4.20, 4.27] |
| Blender 4.5.3 | 0.860 s | 3.01 [2.97, 3.03] | 4.37 [2.78, 4.84] | 4.52 [4.43, 4.58] |
| O3DE | 1.608 s | 2.53 [2.50, 2.57] | 3.40 [2.50, 3.45] | 5.46 [5.38, 5.49] |
| zstd 1.5.7 | 34.3 ms | 2.50 [2.48, 2.52] | 3.74 [3.38, 4.03] | 3.71 [3.66, 3.74] |
| CPython 3.13.18 (`python313.dll`) | 58.2 ms | 1.74 [1.73, 1.76] | 2.18 [2.06, 2.36] | 3.26 [3.24, 3.29] |
| curl 8.23.0 (`libcurl.dll`) | 32.6 ms | 2.02 [2.00, 2.06] | 2.71 [2.66, 3.13] | 2.62 [2.60, 2.66] |
| uv 0.13.13 | 0.773 s | 2.34 [2.26, 2.41] | 3.45 [2.26, 3.52] | 3.87 [3.76, 3.98] |
| CMake 3.31.12 (MSVC) | 0.341 s | 2.10 [2.09, 2.18] | 2.12 [1.96, 2.25] | 3.54 [3.51, 3.62] |
| DuckDB 1.5.6 (MSVC) | 0.625 s | 1.69 [1.67, 1.73] | 2.36 [1.56, 2.52] | 3.09 [3.03, 3.14] |
| rust-analyzer 2026-12-07 | 0.367 s | 2.89 [2.83, 2.93] | 5.29 [2.70, 6.19] | 4.98 [4.88, 5.04] |
| protoc 33.6 (MSVC) | 0.240 s | 2.07 [1.97, 2.12] | 1.93 [1.90, 2.08] | 3.19 [3.08, 3.28] |
| Ninja 1.13.2 (MSVC) | 64.8 ms | 2.01 [2.00, 2.03] | 2.70 [2.32, 2.76] | 2.99 [2.96, 3.03] |

Geometric means: RAD 2.32, RAD with large pages 3.42, the faster RAD mode of
each program 2.31, LLD 3.70. Earlier snapshots follow.

Native Windows links of public applications replayed with
`scripts/bench-windows-apps.py --bald-no-large-pages`: fresh full links
with a full PDB, `BALD_CACHE=0`, warm inputs; every output passed runtime
and LLDB checks. 2026-12-09, AMD EPYC 9254 (24 cores, 48 threads, Windows
Server 2025), Bald debcfd8cf, medians of 8 rounds in position- and
predecessor-balanced order, paired median ratios over Bald with 95%
bootstrap intervals. "Fastest RAD" is the faster of RAD 0.9.28-alpha's two
page modes; Bald beat both in all 96 rounds. "No large pages" is the same
Bald with `BALD_LARGE_PAGES=0`, as an ordinary desktop terminal runs it:
UAC drops the lock-memory privilege from its token, so Bald gets large
pages only elevated or where the privilege was granted to a standard
account. LLD, slower than RAD on every one of these applications when last
timed (LLD/Bald 2.12-3.35), is not timed here (`--include-lld` restores it):

| Program | Bald | No large pages/Bald | Fastest RAD/Bald | Other RAD mode/Bald |
|---|---:|---:|---:|---:|
| SQLite 3.50.4 | 33.0 ms | 1.12 [1.11, 1.12] | 2.34 [2.34, 2.37] | 2.58 |
| ripgrep 15.1.0 | 101.7 ms | 1.17 [1.15, 1.20] | 1.56 [1.54, 1.59] | 1.63 |
| Godot 4.4.1 | 0.761 s | 1.23 [1.21, 1.25] | 1.59 [1.57, 1.61] | 1.80 |
| Clang 22.1.8 | 0.653 s | 1.29 [1.26, 1.30] | 2.06 [2.03, 2.08] | 2.27 |
| LLD 22.1.8 | 0.423 s | 1.25 [1.22, 1.26] | 1.92 [1.90, 1.93] | 2.12 |
| Blender 4.5.3 | 1.204 s | 1.17 [1.14, 1.20] | 1.98 [1.92, 2.00] | 2.15 |
| zstd 1.5.7 | 38.1 ms | 1.21 [1.18, 1.23] | 2.24 [2.22, 2.24] | 2.32 |
| CPython 3.13.18 (`python313.dll`) | 63.4 ms | 1.22 [1.20, 1.23] | 1.63 [1.61, 1.66] | 1.65 |
| curl 8.23.0 (`libcurl.dll`) | 39.0 ms | 1.12 [1.09, 1.14] | 1.69 [1.67, 1.71] | 2.08 |
| uv 0.13.13 | 0.966 s | 1.30 [1.28, 1.31] | 1.74 [1.74, 1.75] | 1.87 |
| CMake 3.31.12 (MSVC) | 0.404 s | 1.20 [1.17, 1.29] | 1.76 [1.75, 1.79] | 1.89 |
| DuckDB 1.5.6 (MSVC) | 0.696 s | 1.22 [1.19, 1.22] | 1.45 [1.43, 1.47] | 1.58 |

Geometric means: no large pages 1.20, fastest RAD 1.81. Without large pages
Bald was still faster than the fastest RAD in 95 of 96 rounds (the other a
115 ms CPython link, against a 77 ms median), 1.19 (DuckDB) to 2.11
(SQLite) times on medians. Before debcfd8cf, which reuses freed buffers and
faults the allocator's memory in on a helper thread when large pages are
missing, the same no-large-pages links were 7-13% slower than now on the
largest of these (Clang, Godot, Blender, uv; paired A/B on this host); the
small ones and every link with large pages were unchanged. Against the
previous snapshot (Bald deb938fd0, 2026-12-08, 12 rounds), Bald's medians
fell 5-11% for Godot, Clang, LLD, Blender, zstd and DuckDB, 3-5% for uv and
CMake and 1-2% for SQLite, CPython and curl; ripgrep was 1.6% slower. RAD's large-pages mode was its faster one for the
larger links, its normal mode for SQLite, zstd and curl.

A later snapshot of the default set (`scripts/bench-windows-apps.py`, 12
rounds, same host, 2026-12-10, Bald dab69bf46c), after idle workers on
Windows stopped spinning unless other programs keep the machine busy
(`third-party/rayon-core/BALD-PATCH.md`); every output validated:

| Program | Bald | RAD/Bald | RAD large pages/Bald |
|---|---:|---:|---:|
| SQLite 3.50.4 | 30.7 ms | 2.49 [2.46, 2.51] | 3.06 [3.04, 3.11] |
| ripgrep 15.1.0 | 93 ms | 1.78 [1.76, 1.80] | 1.82 [1.79, 1.84] |
| Godot 4.4.1 | 0.661 s | 2.04 [2.03, 2.06] | 1.82 [1.81, 1.83] |
| Clang 22.1.8 | 0.563 s | 2.62 [2.60, 2.65] | 2.37 [2.35, 2.40] |
| LLD 22.1.8 | 0.366 s | 2.47 [2.36, 2.52] | 2.23 [2.15, 2.34] |
| Blender 4.5.3 | 1.173 s | 2.22 [2.20, 2.25] | 2.05 [2.03, 2.07] |
| O3DE | 1.716 s | 2.34 [2.33, 2.35] | 2.16 [2.14, 2.17] |

A later snapshot of the default set, 2026-12-12, Bald 9afba41dda, same
host (`scripts/bench-windows-apps.py --rounds 6`, paired median ratios;
every output validated). The host's memory was mostly standby page cache
(about 310 of 382 GB), where large-page acquisition can be slow; in these
rounds it mostly was not. Against dab69bf46c's snapshot above, Blender's
link fell 23%, O3DE's 3%, Godot's 5% and SQLite's 10%; Clang's, LLD's and
ripgrep's are within 2% (see the 2026-12-12 sections of
`performance-notes.md`):

| Program | Bald | RAD/Bald | RAD large pages/Bald |
|---|---:|---:|---:|
| SQLite 3.50.4 | 27.7 ms | 2.80 | 3.03 |
| ripgrep 15.1.0 | 92 ms | 1.81 | 1.76 |
| Godot 4.4.1 | 0.625 s | 2.19 | 1.93 |
| Clang 22.1.8 | 0.571 s | 2.58 | 2.34 |
| LLD 22.1.8 | 0.360 s | 2.48 | 2.25 |
| Blender 4.5.3 | 0.900 s | 2.89 | 2.68 |
| O3DE | 1.662 s | 2.41 | 2.84 |

Three more programs (`scripts/bench-windows-apps.py --only ninja protoc
rust-analyzer --rounds 6`), 2026-12-12, Bald 37d2acc029, same host;
paired median ratios with 95% bootstrap intervals, every output of every
arm validated. rust-analyzer 2026-12-07 is a release build with full
debug information and no LTO (42 MB image, 556 MB PDB); protoc 33.6 is
Abseil-heavy C++ compiled by MSVC; Ninja 1.13.2 is a small MSVC link:

| Program | Bald | RAD/Bald | RAD large pages/Bald |
|---|---:|---:|---:|
| Ninja 1.13.2 (MSVC) | 78.9 ms | 1.66 [1.64, 1.67] | 1.73 [1.70, 1.89] |
| protoc 33.6 (MSVC) | 0.241 s | 2.05 [2.04, 2.16] | 1.83 [1.81, 1.87] |
| rust-analyzer 2026-12-07 | 0.365 s | 2.93 [2.87, 2.97] | 2.71 [2.68, 2.78] |

Desktop settings, 2026-12-10, Bald 8927f9034b, same host
(`scripts/bench-windows-apps.py --bald-no-large-pages`, 8 rounds, every
output validated): desktop scheduler quanta (`Win32PrioritySeparation`
0x26), Defender real-time protection on with no exclusions for the inputs,
tools or outputs, and Bald without large pages as a non-elevated terminal
runs it. RAD needs the lock-memory privilege for its large-pages mode too,
so "RAD" is what a desktop gets from it:

| Program | Bald, no large pages | Bald | RAD/Bald no large pages | RAD large pages/Bald no large pages |
|---|---:|---:|---:|---:|
| SQLite 3.50.4 | 38.0 ms | 34.0 ms | 2.10 | 2.53 |
| ripgrep 15.1.0 | 121 ms | 102 ms | 1.46 | 1.49 |
| Godot 4.4.1 | 0.909 s | 0.678 s | 1.49 | 1.33 |
| Clang 22.1.8 | 0.752 s | 0.563 s | 1.96 | 1.78 |
| LLD 22.1.8 | 0.485 s | 0.364 s | 1.86 | 1.68 |
| Blender 4.5.3 | 1.408 s | 1.159 s | 1.84 | 1.71 |
| O3DE | 2.269 s | 1.758 s | 1.74 | 1.60 |

Bald without large pages beat both RAD modes in every round (its slowest
round against RAD's faster mode: 0.76 of RAD's time, Godot). The desktop
settings themselves moved the large links by under 3% against the
server-settings snapshot above (Bald dab69bf46c), for Bald and RAD alike;
Bald's short SQLite and ripgrep links were 10% slower. Losing large pages is the desktop's real cost: 1.22-1.36 times on
Godot, Clang, LLD and Blender, the same under server settings (12 rounds,
Bald 8927f9034b), and wider than on 2026-12-09 (1.17-1.29) because links
with large pages have since got faster. Validation retried a sharing
violation 12 times while the scanner still held a fresh image; no link
failed.

Chromium's `chrome.dll` (pinned revision, monolithic full-debug build, 23,844
inputs) replayed with `scripts/bench-chromium-windows.py`: 2026-12-08, the
same EPYC 9254 host, Bald deb938fd0, one warmup and six balanced rounds per
arm, every output passed the runtime and LLDB probes. Paired median ratios,
rival/Bald, with 95% bootstrap intervals; Bald was fastest in every round
(slowest Bald link 7.04 s, fastest rival link 24.68 s):

| Linker | Median | Rival/Bald |
|---|---:|---:|
| Bald | 7.01 s | |
| LLD 24 (Chromium's) | 24.90 s | 3.56 [3.54, 3.58] |
| RAD 0.9.28-alpha, large pages | 30.35 s | 4.34 [4.31, 4.36] |
| RAD 0.9.28-alpha | 33.08 s | 4.73 [4.70, 4.76] |

Bald 78e711e8e took 7.82 s the same morning and 5e419f9316 took 10.70 s on
2026-12-06. Most of the morning's gain is parallel PDB, extraction and
placement work, and leaving the PDB's multi-gigabyte mapped view for the
process exit to unmap (817700ed1).

RAD omits the CFG tables and CET metadata the command asks for; Bald keeps
both.

Incremental edits: `scripts/bench-incremental-windows.py` replays twelve
source edits to a Debug Clang 22.1.8 build (four files, three edits each)
and relinks `clang.exe` with each linker. 2026-12-06, the same EPYC 9254
host after a reboot, Bald 5e419f9316. Five replays, each from fresh outputs
after one untimed link per arm, with the arm order rotated so each arm takes
the fresh link first once; each link is timed as a build sees it (until the
output is complete and the build's pipes are released), with no arm running
beside another's leftover work. Medians across the replays, ranges in
brackets (`scripts/summarize-incremental-windows.py`); every output passed
its checks:

| | Fresh link | Edit a body, comment or new helper (median of 9) | Edit adding an `#include` and a new import (median of 3) | All 13 links |
|---|---:|---:|---:|---:|
| Bald `/INCREMENTAL` | 1.87 s [1.84, 1.89] | 0.72 s [0.71, 0.77] | 1.75 s [1.72, 1.82] | 13.8 s [13.6, 13.8] |
| Bald `/INCREMENTAL:NO` | 1.77 s [1.75, 1.83] | 1.78 s [1.77, 1.79] | 1.82 s [1.81, 1.83] | 23.3 s [23.2, 23.3] |
| RAD 0.9.28-alpha | 3.16 s [3.13, 3.21] | 3.24 s [3.23, 3.32] | 3.23 s [3.20, 3.28] | 43.4 s [42.9, 44.0] |
| LLD 22.1.8 | 7.03 s [7.01, 7.07] | 7.06 s [7.04, 7.07] | 7.06 s [7.04, 7.10] | 91.8 s [91.7, 91.8] |
| MSVC `link.exe /INCREMENTAL` (14.52) | 11.92 s [11.79, 12.03] | 12.72 s [12.67, 12.80] | 12.81 s [12.66, 13.22] | 147.3 s [145.5, 150.6] |

Bald patched the image for all 60 edits. An edit that adds an `#include`
reorders the object's declarations, so Bald selects archive members again,
which costs most of a full load. A fresh `/INCREMENTAL` link costs about
0.1 s more than a plain one: it also lays out objects for patching and builds
the relink cache the patches use.

Concurrent links: `scripts/bench-windows-link-sets.py` replays all 46 links
of a CPython 3.13 MSVC build (`/Zi` objects, full PDBs) with at most J at
once, and starts N copies of one captured link together. 2026-12-07, the same
EPYC 9254 host; Bald 4486d1f17 against 22163729a, which read each object's
compiler PDB again and did not confine short Windows links to a cache domain.
Makespan medians (six rounds for the set, twelve for the copies, rotated arm
order), Bald 4486d1f17's ratio to 22163729a in brackets (the N-copy rows ran
its two Windows changes applied to 22163729a); every link exited 0 and wrote
its image and PDB:

| Workload | Bald 4486d1f17 | Bald 22163729a | LLD 22.1.8 | MSVC `link.exe` 14.52 |
|---|---:|---:|---:|---:|
| CPython build, J=1 | 1.283 s (0.865) | 1.483 s | 2.407 s | 2.423 s |
| CPython build, J=8 | 0.210 s (0.865) | 0.241 s | 0.387 s | 0.419 s |
| CPython build, J=48 | 0.155 s (0.895) | 0.173 s | 0.319 s | 0.321 s |
| 12 × `python313.dll` | 0.191 s (0.359) | 0.528 s | 0.296 s | |
| 48 × `python313.dll` | 0.691 s (0.272) | 2.510 s | 0.725 s | |
| 48 × `libcurl.dll` | 0.323 s (0.828) | 0.387 s | 0.454 s | |
| 48 × SQLite | 0.142 s (1.016) | 0.142 s | 0.308 s | |

The set's CPU time fell from 7.8 to 2.4 s (J=1). 22163729a opened the shared
`vc143.pdb` once per object; 48 links doing so at once serialized on that
file, 1.6 s per link.

9254208cd then confined each short link to the SMT sibling of the CPU it
starts on rather than always the first: piled links had crowded the first
siblings and left the others idle. Against 4486d1f17's placement, N copies
at once (24 rounds, an identical-binary control within 3%): SQLite 0.784
(N=48) and 0.861 (96), zstd 0.942 (48), curl 0.904 (48), `python313.dll`
0.870 (48); one link at a time unchanged. Whole build sets, 2026-12-08
evening at Bald 9d90f0f86 (six rounds), with uv's 82 links (build scripts,
proc-macro DLLs and `uv.exe`, Cargo profiling profile), rival/Bald paired
median ratios in brackets:

| Link set | Bald | LLD 22.1.8 | MSVC `link.exe` 14.52 |
|---|---:|---:|---:|
| uv, J=1 | 3.411 s | 8.707 s (2.55) | 9.382 s (2.75) |
| uv, J=8 | 1.316 s | 3.927 s (2.96) | 4.405 s (3.35) |
| uv, J=48 | 1.159 s | 3.358 s (2.90) | 3.959 s (3.41) |
| CPython, J=1 | 1.028 s | 2.411 s (2.35) | 2.428 s (2.36) |
| CPython, J=8 | 0.155 s | 0.386 s (2.51) | 0.416 s (2.69) |
| CPython, J=48 | 0.105 s | 0.317 s (3.01) | 0.321 s (3.07) |

Bald's set times fell 5-7% from the same morning's run (78e711e8e: uv
3.600, 1.394 and 1.226 s; CPython 1.103, 0.167 and 0.110 s); LLD's and
MSVC's were unchanged within 3%.

Developer edit loops, 2026-12-12, CHERRY-WIN (Ryzen 7 7700X), Bald
1a7850875a: each edit appends a function to one source file, runs the build
tool, then runs the built program and checks its output (every program at
every edit passed). Linkers alternate in blocks with the first edit of each
block discarded; medians of 5-10 warm edits per linker. Rust uses Cargo's dev
profile with rustc's default flags (Bald patches Cargo binaries despite
rustc's `/OPT:REF`; the others relink in full); the C++ builds pass
`/INCREMENTAL`, which `link.exe` honours and LLD and RAD ignore. Whole-edit
time, then the link step alone in brackets:

| Program | Bald | MSVC `link.exe` 14.52 | LLD 22.1.8 | RAD 0.9.28-alpha |
|---|---:|---:|---:|---:|
| ruff 0.14.9, `cargo build` | 1.30 s (0.113) | 4.45 s (3.23) | 3.84 s (2.55) | 2.50 s (1.19) |
| rust-analyzer 271bcc0, `cargo build` | 2.35 s (0.108) | 4.92 s (2.66) | 4.03 s (1.70) | 3.12 s (0.79) |
| CMake 3.31.12 Debug `/ZI`, Ninja | 1.56 s (0.094) | 1.88 s (0.422) | 2.77 s (1.306) | 2.13 s (0.627) |
| Godot 4.4.1 editor `dev_build`, SCons (two links) | 10.9 s (0.589) | 11.3 s (1.722) | 16.5 s (6.871) | 12.2 s (2.576) |

Godot's edit time is mostly SCons and the compiler. `cargo test` binaries
stay on full links; the measurement that decided it (the layout made
rebuilds after an edit faster, but scratch builds slower and larger) is in
the performance notes. Scripts and findings are in
[performance notes](performance-notes.md#windows-developer-edit-loops-ryzen-7700x-2026-12-12).

Same host and day, Bald 9227c91d48. On a quiet machine, rust-analyzer's
`dev-rel` final link (1.77 GB of inputs, `/OPT:REF,ICF`, `/DEBUG`) replayed
cold 5 times each: Bald 0.572 s, RAD 0.864, LLD 1.567, `link.exe` 2.276.
Inside a busy build Bald trails LLD. Relinking ruff's 87 workspace test
executables while Cargo recompiles 42 crates at `-j 16` took 21.3 s with
Bald, 18.5 with LLD, 23.5 with RAD and 23.0-23.3 with `link.exe`; Bald's
build used about 50 s more CPU than LLD's. At `-j 1` the summed link times
were 43.4 s for Bald (one worker under the jobserver; 15.4 s with it
hidden), 49.0 for LLD, 24.7 for RAD and 65.5 for `link.exe`. Analysis is in
the [performance notes](performance-notes.md#links-inside-a-busy-cargo-build-bald-trails-lld).

The previous snapshot (2026-11-24 to 26, Ryzen 9 9950X, 16 cores) measured
Bald 1.15-1.66 times faster than the fastest RAD and 1.65-2.13 times faster
than LLD on the applications above, and 12.44 s for `chrome.dll`. The hosts
differ, so the two snapshots do not measure a change in Bald.

See the [Windows runbook](../scripts/windows-perf.md).

### Mach-O

2026-12-13, Apple M4 (4P+6E, APFS), macOS 26.1 with SDK 26.1. Bald is the
release build of `ffeb3940b5`. The other linkers are Apple
`ld` 1230.1 and Homebrew `ld64.lld` 23.1.0. Each row used identical inputs
and link arguments across linkers, with `-O2` for the LLVM links. We removed
the output before each sample, disabled Bald's cache and incremental layout,
and used its default fork mode. Times are medians of 11 rounds with rotating
linker order. Ratios divide the other linker's median by Bald's and include
95% paired bootstrap intervals. The README's Mach-O figures are geometric
means across these 13 rows. `scripts/bench-macho-captures.py` reproduces the
table from the published captures.

| Program | Bald | Apple `ld` | `ld64.lld` 23.1.0 |
|---|---:|---:|---:|
| clang 21 | 136 ms | 1.51 [1.46, 1.54] | 2.10 [2.04, 2.15] |
| lld 21 | 81 ms | 1.47 [1.44, 1.48] | 2.12 [2.08, 2.14] |
| opt 21 | 73 ms | 1.47 [1.45, 1.51] | 2.13 [2.10, 2.18] |
| libLLVM.dylib 21 | 89 ms | 1.35 [1.32, 1.37] | 2.20 [2.16, 2.23] |
| swift-format, release (SwiftPM) | 72 ms | 1.55 [1.36, 1.58] | 2.35 [2.06, 2.38] |
| ruff, debug | 87 ms | 1.61 [1.60, 1.63] | 2.80 [2.76, 2.84] |
| ruff, release (ThinLTO) | 54 ms | 1.83 [1.81, 1.85] | 2.73 [2.70, 2.75] |
| typst, debug | 131 ms | 1.73 [1.71, 1.74] | 2.95 [2.93, 2.97] |
| typst, release (ThinLTO) | 46 ms | 1.66 [1.64, 1.68] | 2.40 [2.37, 2.43] |
| rust-analyzer, debug | 231 ms | 1.62 [1.60, 1.64] | 3.26 [3.22, 3.31] |
| rust-analyzer, release | 63 ms | 1.83 [1.78, 1.87] | 2.95 [2.88, 2.97] |
| ripgrep, debug | 28 ms | 1.87 [1.82, 1.92] | 2.87 [2.84, 2.92] |
| ripgrep, release | 15 ms | 2.14 [2.06, 2.19] | 2.77 [2.67, 2.80] |

The LLVM 21.1.0, rust-analyzer (`3332931`), and ripgrep 15.2.0 rows use
October captures. We rebuilt the other inputs from SwiftFormat 602.0.0
with Swift 6.2.1, and Ruff 0.16.9 and Typst 0.14.2 with Rust 1.99.0. Ruff
and Typst release inputs use ThinLTO. Each linker's output passed the same smoke check for its row.
The [September scorecard](https://github.com/kevinheavey/bald/blob/b205f7ac010535733b947e83be2f33cad8d6e56c/BENCHMARKS.md#real-programs)
has different input captures and cannot be used to calculate a
release-to-release speedup.

A separate 2026-12-03 check on the larger Bald 1.0.0 debug build is not in the table.
Medians of 5 runs were 1.09 s for Bald, 1.44 s for Apple `ld` and 2.61 s
for `ld64.lld`, and every output ran.

#### Mach-O links on Linux against Mold 3.1

2026-12-26, AMD EPYC 9454P (48 cores, 96 threads, Linux 6.8, ext4). Bald is the
plain release build of `f5e9a4ad6f`, and Mold is the 3.1.0 release's
`ld64.mold`. The links are the captures above and three more, with warm inputs
and a new output each time; medians of 15 interleaved rounds. The numbers are
Mold's time divided by Bald's, with Bald's cache and incremental layout off
except in the last column.

| Program | Bald | Default threads | 16 | 8 | 4 | 2 | 1 | Default threads, Bald's default cache |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| clang 21 | 125 ms | 2.00 | 1.54 | 1.45 | 1.40 | 1.20 | 1.09 | 1.91 |
| lld 21 | 87 ms | 2.13 | 1.49 | 1.41 | 1.39 | 1.21 | 1.10 | 2.02 |
| opt 21 | 79 ms | 2.18 | 1.55 | 1.42 | 1.37 | 1.23 | 1.11 | 2.04 |
| libLLVM.dylib 21 | 88 ms | 2.38 | 1.68 | 1.63 | 1.52 | 1.27 | 1.10 | 2.24 |
| swift-format, release | 63 ms | 2.64 | 1.52 | 1.56 | 1.52 | 1.36 | 1.20 | 2.51 |
| ruff, debug | 83 ms | 2.48 | 1.88 | 1.85 | 1.74 | 1.41 | 1.26 | 2.38 |
| ruff, release | 63 ms | 2.45 | 1.63 | 1.59 | 1.58 | 1.38 | 1.20 | 2.46 |
| typst, debug | 126 ms | 2.35 | 1.85 | 1.84 | 1.75 | 1.41 | 1.31 | 2.31 |
| typst, release | 59 ms | 2.87 | 2.00 | 1.76 | 1.72 | 1.45 | 1.29 | 2.62 |
| rust-analyzer, debug | 160 ms | 2.81 | 2.48 | 2.11 | 1.93 | 1.53 | 1.40 | 2.68 |
| rust-analyzer, release | 65 ms | 2.84 | 2.11 | 2.05 | 1.91 | 1.45 | 1.33 | 2.85 |
| ripgrep, debug | 44 ms | 2.77 | 1.40 | 1.40 | 1.43 | 1.32 | 1.24 | 2.58 |
| ripgrep, release | 24 ms | 3.65 | 1.77 | 1.64 | 1.50 | 1.37 | 1.19 | 3.27 |
| clang-tblgen 21 | 18 ms | 3.36 | 1.44 | 1.33 | 1.25 | 1.20 | 1.18 | 3.13 |
| llvm-tblgen 21 | 16 ms | 4.83 | 1.49 | 1.43 | 1.42 | 1.39 | 1.20 | 4.47 |
| Bald 1.0.0, debug | 526 ms | 2.20 | 2.16 | 1.88 | 1.54 | 1.20 | 1.18 | 2.00 |
| Geometric mean | | 2.68 | 1.73 | 1.63 | 1.55 | 1.33 | 1.21 | 2.53 |

Six small programs (OpenSSL, SQLite, Zstandard, Swift, Objective-C and C++
threads) at default threads have a geometric mean of 3.89.

- Mold is slower with its default count on this host than with 16 threads. Bald's
  default against the best of Mold's times at any of these counts is
  1.08 to 2.55, with a geometric mean of 1.68.
- With one thread only three programs reach 1.3, and with two, six stay below
  it: the LLVM links but llvm-tblgen, and the Bald debug build. The time is spread over all stages.
- The default cache costs small links 1 to 3 ms. With 4 threads that leaves
  clang-tblgen, llvm-tblgen and ripgrep's release build at 1.14 to 1.29.

### ELF cross-links on macOS

On the M4 (2026-10-13), across static, PIE and shared synthetic x86-64 and
AArch64 links, Mold/Bald is 2.45–2.84 and LLD/Bald 2.13–2.81
(`scripts/bench-cross-elf.py`; screening only).

### Other ELF architectures

`scripts/bench-cross-arch.py` links CMake 3.31.10 for i386, ARM (hard
float), ppc32, ppc64 (ELFv1, big-endian), ppc64le, s390x, LoongArch, m68k,
SPARC64 and SH-4. It builds a release (`-O2`, about 6 MB output) and a debug
(`-O0 -g`, about 300 MB from 1.27 GB of archive members) variant with Debian
trixie's GCC 14 cross compilers. It then replays each final link with the
linker arguments of GCC's driver, inside the same container. Every output
must run `cmake --version` under QEMU before timing. The captures are
published in `bald-artifacts` (`captures-linux-x64`,
`cmake-cross-arch-41d482000db2e0f9`, 1.9 GB), which `prepare` fetches in a
few minutes rather than compiling them; the container installs from Debian's
2026-12-11 snapshot, whose packages the captures' sysroots must match. The table shows 15
order-balanced rounds per row, warm inputs, fresh outputs, default fork mode
and `BALD_CACHE=0`. Ratios are another linker's time over Bald's (geometric
mean of paired ratios, 95% interval; above 1 means Bald is faster). Host:
i9 (8P+16E cores, 32 threads), ext4, 2026-12-11. Bald `a7cae29b80`, Mold
3.0.0 and Wild `6a9928141e`, all plain release builds; Debian's LLD 22.1.8.

| Workload | Bald, all threads | Mold | LLD | Bald, 4 threads | Mold | LLD |
|---|---:|---:|---:|---:|---:|---:|
| i386 release | 23 ms | 2.02 [1.96, 2.08] | 2.32 [2.18, 2.47] | 32 ms | 0.95 [0.91, 1.00] | 2.03 [1.97, 2.09] |
| i386 debug | 230 ms | 1.05 [0.95, 1.17] | 1.54 [1.50, 1.58] | 349 ms | 0.97 [0.96, 0.99] | 1.57 [1.55, 1.59] |
| ARM release | 32 ms | 1.66 [1.59, 1.72] | 2.21 [2.13, 2.29] | 42 ms | 0.93 [0.89, 0.97] | 1.83 [1.77, 1.89] |
| ARM debug | 291 ms | 0.83 [0.79, 0.88] | 1.45 [1.44, 1.47] | 443 ms | 0.90 [0.87, 0.93] | 1.43 [1.40, 1.47] |
| ppc32 release | 25 ms | 1.88 [1.78, 1.98] | 4.52 [4.40, 4.63] | 34 ms | 1.01 [0.96, 1.06] | 3.40 [3.30, 3.50] |
| ppc32 debug | 215 ms | 0.91 [0.88, 0.94] | 1.83 [1.81, 1.85] | 325 ms | 1.06 [1.05, 1.06] | 1.85 [1.83, 1.87] |
| ppc64le release | 22 ms | 2.23 [2.14, 2.32] | 3.82 [3.62, 4.03] | 32 ms | 1.17 [1.11, 1.24] | 2.79 [2.68, 2.90] |
| ppc64le debug | 184 ms | 1.07 [1.05, 1.09] | 2.23 [2.18, 2.28] | 304 ms | 1.16 [1.15, 1.18] | 2.08 [2.04, 2.11] |
| s390x release | 25 ms | 1.80 [1.74, 1.86] | 2.22 [2.11, 2.33] | 33 ms | 0.93 [0.87, 0.99] | 1.86 [1.80, 1.93] |
| s390x debug | 242 ms | 0.81 [0.79, 0.84] | 1.45 [1.42, 1.48] | 364 ms | 0.93 [0.92, 0.95] | 1.53 [1.51, 1.55] |
| m68k release | 23 ms | 2.24 [2.16, 2.32] | | 30 ms | 1.09 [1.04, 1.13] | |
| m68k debug | 219 ms | 0.91 [0.86, 0.96] | | 337 ms | 0.99 [0.98, 1.00] | |
| SPARC64 release | 26 ms | 1.89 [1.81, 1.97] | | 35 ms | 1.00 [0.96, 1.05] | |
| SPARC64 debug | 240 ms | 0.84 [0.80, 0.89] | | 358 ms | 0.96 [0.95, 0.97] | |
| SH-4 release | 24 ms | 2.02 [1.96, 2.07] | | 31 ms | 1.03 [0.98, 1.10] | |
| SH-4 debug | 227 ms | 0.93 [0.87, 1.00] | | 336 ms | 1.02 [1.01, 1.04] | |

LLD has no m68k or SH-4 emulation and rejects GCC's SPARC `-relax`.

- **ppc64 (ELFv1)** needs Bald's GNU ld behaviour (`--flavor ld.bfd`).
  Bald's default LLD mode refuses ELFv1, as LLD does, and Mold 3.0.0 fails
  ("bad relocation in .opd"). With `ld.bfd`, Bald takes 53 ms (release) and
  462 ms (debug) at all threads.
- **LoongArch.** GCC 14 puts some COMDAT functions' call-site tables in the
  ungrouped `.gcc_except_table`, as label differences into the function, and
  LLD rejects those records when another object's copy wins. Bald's LLD mode
  did too until it wrote zero into the dead records, as GNU ld and Mold do
  (2026-12-11). At that commit, 7 rounds at all threads: Bald 38 ms
  (release) and 249 ms (debug), Mold/Bald 2.05 and 2.35; Wild is faster,
  Wild/Bald 0.66 and 0.86. With `ld.bfd`, Bald earlier took 43 ms and
  342 ms.

GNU ld 2.44, measured once on the same inputs, took 8-20x Bald's time.
Bald's `ld.bfd` behaviour costs 1.05-1.7x its default on the same links,
not yet investigated.

Bald reads only little-endian 64-bit ELF, so it transcodes every 32-bit
or big-endian input, contents included, into an arena copy. On a debug link
that is about 1.5 GB of fresh memory, and its page faults were most of the
gap to Mold. `a7cae29b80` backs those copies with huge pages when the pool
has at most eight workers. At four threads the debug links took 15-18% less
time than with `8d341d6d64`, and release links up to 9% less. At 16-32
workers the advice made them 3-8% slower, because one worker zeroes each
2 MiB page while the others wait, so wide pools keep small pages.

Since `bald-input-splice`, an object of at least 256 KiB mapped from its
file (as archive members are) is not copied: its image is a prefix of
rewritten tables followed by its own file pages, mapped again. Against
`b1356f0ccd`, 11 rounds on the same host (2026-12-11):

| Debug link | All threads | Mold/Bald | 4 threads | Mold/Bald |
|---|---:|---:|---:|---:|
| i386 | 216 -> 190 ms | 0.99 | 339 -> 311 ms | 1.07 |
| ARM | 284 -> 256 ms | 0.86 | 431 -> 405 ms | 0.96 |
| ppc32 | 209 -> 179 ms | 1.07 | 322 -> 292 ms | 1.16 |
| s390x | 236 -> 202 ms | 0.95 | 360 -> 337 ms | 0.99 |
| m68k | 214 -> 185 ms | 1.03 | 338 -> 304 ms | 1.08 |
| SPARC64 | 235 -> 204 ms | 0.93 | 352 -> 329 ms | 1.02 |
| SH-4 | 218 -> 193 ms | 1.01 | 337 -> 305 ms | 1.10 |

The full tables above predate both changes.

### WebAssembly and many-core

On 2026-12-03, Bald ran the 49-workload scorecard on an AMD EPYC 9454P
against LLD 23.1.4 and Wild `6a9928141e`: `87c01ff3f8` for 45 workloads and
`73abf59c8b` for the four its later changes affect (`core-lto-thin`,
`core-lto-full`, `rust-ripgrep`, `core-data-16mib`), re-measured as a
standard selection. The eight-thread confirmation pass measured these
geometric mean speedups across comparable workloads.

| Competitor | Workloads | Speedup | 95% interval |
| --- | ---: | ---: | ---: |
| LLD | 49 | 4.84× | 4.79–4.89× |
| Wild | 36 | 1.72× | 1.70–1.73× |

Bald won every comparable cell at every thread count: 196 against LLD and
144 against Wild. Wild failed the link or output checks on the other 13
workloads. At eight threads Bald took 0.87× LLD's time for full LTO and
0.76× for ThinLTO.

The [WebAssembly benchmark guide](../scripts/WASM-BENCHMARKS.md) defines the
49-workload Wasm scorecard; the [many-core scorecards](../scripts/bench-many-core.md)
cover Wasm and RISC-V scaling.

## How to read the results

- Small links can be dominated by process and output setup; very large links
  expose different scaling limits.
- A wall-time win does not imply lower CPU or memory. Early caller exit makes
  completion latency a distinct metric.
- LTO measurements include work the linker orchestrates.
- "Lower latency" is `1 - Bald/Wild`; speedup is `Wild/Bald`.

Rejected experiments are in [clanker-docs/performance-notes.md](performance-notes.md).

## Large-C++ corpus

The 21 workloads in
[Mold's README](https://github.com/rui314/mold/blob/99d79c429bda8630330c806b33ca724a770ac637/README.md#benchmark):
Blender, Chromium, Clang, ClickHouse, Firefox, Godot, LibreOffice, PyTorch
and TensorFlow in debug and release, plus Chromium debug/release ARM64 and
Firefox debug ARM64. PGO selection trains on some of them
([pgo/README.md](../pgo/README.md)).

Inputs are pinned to [Zenodo record 21882261](https://zenodo.org/records/21882261)
(archive MD5 `b0f80c0367464bc93df37dee8582ef9c`, 27,026,675,752 bytes;
inventory `scripts/corpora/mold-readme.json.gz`). The workloads are about
133.1 GiB; upstream recommends 200 GiB of free ext4 and 64 GiB of RAM. All 21
also complete sequentially with 16 GiB of RAM on a 20 GiB scratch volume.

With `--download` and no archive at `--archive`, each requested workload
published in the `mold-readme-linux-x64` release of
[bald-artifacts](https://github.com/kevinheavey/bald-artifacts) (pinned in
`scripts/artifacts.json`) downloads on its own, with no credentials and
without Zenodo; only workloads not yet published fall back to the whole
archive. `--workload NAME` (repeatable) prepares a subset.

Published: Clang, ClickHouse, Godot, PyTorch and TensorFlow, debug and
release (10 workloads). Their files are unchanged, system files included:
glibc, libgcc and libstdc++ from the Ubuntu 24.04 system the links were
captured on, and from the Ubuntu 18.04 and 20.04 sysroots TensorFlow and
ClickHouse build against. The same release holds the exact Ubuntu source
packages, copyright files and license texts for those
(`system-sources-{noble,bionic,focal}`), and the sources of the copyleft
components compiled into the applications (`godot-sources`,
`tensorflow-sources`, `clickhouse-sources`); each workload's
`licenses/mold-readme-<application>/README.md` says which. Blender,
Chromium, Firefox and LibreOffice are not mirrored: their own code is
GPL, MPL or bundles LGPL code, whose source at the built revision would
have to be published too, so they still come from Zenodo.

```sh
uv run --script scripts/prepare-large-cpp-corpus.py \
  --archive /path/to/bench.tar.gz --destination /path/to/corpus --download

uv run --script scripts/bench-large-cpp.py \
  --inputs /path/to/corpus/bench --bald /path/to/bald \
  --bald-flavor ld.lld \
  --rival mold=/path/to/mold --require-wins \
  --json /path/to/results.json
```

The default matrix has 84 cases: 21 workloads × fresh/reused output ×
fork/no-fork, full links, warm inputs, cache off. `--suite article` selects
the older 16-case matrix; `scripts/bench-corpus.py` runs the captured and
large-C++ corpora together. `--workload NAME` and `--case fresh.fork` select
subsets (recompute family statistics across all cells before a full-suite
claim); `--resume` continues a report.

Things the runner does that are easy to get wrong by hand:

- `--bald-flavor` matters: GNU and LLD policies select different archive
  members and export sets (the source of twelve originally unqualified
  PyTorch and ClickHouse comparisons). `ld.lld` matches Mold/LLD. Mold's
  `--reproduce` accepts both dialects, so GNU-style options in a capture do
  not identify the original driver.
- Fresh outputs are removed after validation before the next arm links;
  retaining a rival's giant output caused memory pressure.
- Every byte of an existing output is poisoned and an untimed relink must
  reproduce the fresh output exactly, catching stale padding when the inode
  is kept.
- Exports are audited against a reference that supports CREL
  (`0x40000014`): LLD 22 does, LLD 18 silently ignores those relocations. A
  relocation probe checks every linker first. Keep an `ld.lld` wrapper path
  for Rust's bundled LLD, since the invocation name selects the flavor.
  Allowed export differences: `_end`, `_edata`, `__bss_start`, and
  TensorFlow's `__start_linkarr_upb_AllExts`/`__stop_linkarr_upb_AllExts`.
  Use `scripts/elf_exports.py`: readelf's columns shift for GNU-unique
  bindings and IFUNC types.
- Smoke runs (`--version`) cover Blender, Chromium, Clang, ClickHouse and
  Godot; ARM64 outputs run under `qemu-aarch64-static` with `--arm64-runtime
  DIR` (`scripts/fetch-arm64-runtime.sh DIR`). A `--version` run does not
  catch wrong code on unreached paths: a Chromium ARM64 build with misplaced
  16-byte constants still printed its version.

## Benchmark tools

- `scripts/bench-scorecard.py`: canonical Bald/Wild/Mold matrix.
- `scripts/bench-captured-apps.py`: captured real-application links.
- `scripts/bench-rustc.py`: the Rust compiler's `librustc_driver.so` link,
  captured from a Rust bootstrap and replayed against Mold.
- `scripts/bench-large-cpp.py`, `scripts/bench-corpus.py`,
  `scripts/bench-article.py`: large-C++ corpus.
- `scripts/bench-cold-inputs.py`: uncached-input timing.
- `scripts/bench-linker-showcase.py`: large non-LTO linker-heavy cases.
- `scripts/bench-macho.py`: macOS cold-link comparison.
- `scripts/bench-cpu.py`, `scripts/bench-perf.py`: resource and PMU studies.
- `scripts/bench-threads.py`: worker scaling.
- `scripts/bench-ab.py`: focused interleaved A/B comparisons.
- `scripts/bench-setup.sh`: local benchmark corpus setup.

[scripts/README.md](../scripts/README.md) catalogs the rest.

## Automatic workers with warm and evicted inputs

On Linux, compare one release binary against explicit worker limits on
the same Mold README captures. Set `BENCH_ROOT` to the corpus directory
and `OUT` to a separate directory with room for the largest output.

```sh
uv run --script scripts/bench-cold-inputs.py --inputs "$BENCH_ROOT" \
    --output-root "$OUT" --linker bald=target/release/bald \
    --workers 8 --workers 12 --workers 16 --rounds 16 \
    --paired-inputs --json "$OUT/worker-pair.json"
```

The reference omits the worker option. Every other arm appends its
`--threads` limit to a flat response file with no worker override. Each
ratio divides the explicit setting's time by the automatic time. Values
below one favor the explicit limit. Compare each workload separately.

The paired run writes a `bald.worker-pair.v1` report containing the
linker SHA-256, per-capture input fingerprints and two
`bald.worker-sweep.v1` reports under `evicted` and `warm`. Use self-contained
captures with regular files. The harness fingerprints their relative
paths and contents before and after the pair, outside the timed regions.
Each run disables Bald's cache, removes the output before every link
and requires identical output digests across all settings. The pair
also requires matching output digests, CPU affinity and cgroup CPU
quotas across the two runs. To collect a single sweep, omit
`--paired-inputs` for evicted inputs or replace it with `--warm-inputs`.

The harness reads or evicts the input files before
each sample and requires at least 95% or at most 5% resident bytes,
respectively. If eviction falls short, worker sweeps retry it up to
three times before starting the timer and record `eviction_retries`
per workload. A persistent miss aborts the sweep. No timed link is
retried. This controls file data in the OS page cache. It leaves
metadata and the linker binary warm.

Repeat on hosts with different available CPU counts. Inspect affinity
and CPU quota in each report. The production automatic route requires
capacity for at least 12 workers and also depends on workload shape.
A smaller machine exercises the fallback. Use ext4 for performance
decisions. Other filesystems support diagnostic sweeps only.

### Local LLVM diagnostic

The release binary built from `9aae0f2051` ran on a Linux x86-64 Xeon
Platinum 8573C with five visible CPUs, a four-CPU quota and overlayfs.
The input directories contained LLVM 18.1.8 files from
`llvm-config --libdir` and a flat `rsp`. All links used `-shared`.

| Workload | Contents | Bytes including rsp |
| --- | --- | ---: |
| llvm-mid | 338 objects from Core, Analysis and Support | 23,506,620 |
| llvm-many | 793 objects adding CodeGen, X86CodeGen, ScalarOpts and TransformUtils | 64,324,712 |
| llvm-archives | Nine whole archives adding InstCombine and ipo | 86,752,849 |

For each object workload, extract each `libLLVM<name>.a` with
`llvm-ar x` in its own `<name>` directory and write
`printf '%s\n' -shared */*.o >rsp`. For the archive workload, copy the
nine archives and write
`printf '%s\n' -shared --whole-archive *.a --no-whole-archive >rsp`.
Use the paired command above with `--workload llvm-mid --workload llvm-many
--workload llvm-archives`, adding `--workers 2 --workers 4` before the
other widths and setting `--rounds 12`. Run once with `taskset -c 0,1`
and once with `taskset -c 0-3`.

All 864 timed links used the same release binary and input captures.
Each workload produced one output digest across both CPU sets, all
widths and both cache states. Input residency measured 0% before every
evicted link and 100% before every warm link.

Each cell gives the geometric mean of explicit time divided by automatic
time, weighting these three workloads equally. The 95% bootstrap intervals
describe timing noise for this fixed set.

| CPUs | Inputs | 2 workers | 4 workers | 8 workers | 12 workers | 16 workers |
| ---: | --- | --- | --- | --- | --- | --- |
| 2 | evicted | 0.959 [0.843, 1.088] | 0.911 [0.815, 1.019] | 0.934 [0.826, 1.055] | 0.966 [0.851, 1.088] | 1.027 [0.908, 1.160] |
| 2 | warm | 0.992 [0.882, 1.120] | 1.021 [0.897, 1.173] | 0.951 [0.862, 1.051] | 0.981 [0.875, 1.093] | 0.959 [0.847, 1.088] |
| 4 | evicted | 1.516 [1.401, 1.634] | 0.989 [0.926, 1.054] | 1.005 [0.940, 1.075] | 1.048 [0.971, 1.132] | 1.023 [0.932, 1.121] |
| 4 | warm | 1.486 [1.308, 1.700] | 1.041 [0.911, 1.204] | 0.950 [0.876, 1.026] | 1.016 [0.893, 1.152] | 1.023 [0.920, 1.137] |

On four CPUs the two-worker limit took 52% longer with evicted inputs
and 49% longer with warm inputs. The slowdown appeared on each workload.
Every other aggregate interval included parity with automatic selection.
Two incomplete four-CPU attempts failed the residency check before the
retry change. Both completed runs met the limits on the first attempt
for every sample.

These are fallback measurements on one host. Keep the current policy
pending ext4 measurements of the Mold captures with at least 12 and
16 available CPUs. Explicit widths above the available capacity here
measure oversubscription.

## Before and after the audits of 23 to 25 December 2026

Hundreds of bug fixes went in after 23 December, 15:48 UTC. This compares
`0436a4e432`, the last commit before, with `c54505df23` two days later. Both
are release builds made with `scripts/build-release.sh`, without PGO, on Linux
x86-64 with 4 shared CPUs, so there are no times here: instructions were counted by
Callgrind (the machine has no hardware counters) with one thread, `--no-fork`.
Repeats of one build differed by less than 0.1%, except in Mach-O and PE links
below 5 million instructions, where idle workers add a few percent.

```sh
scripts/bench-compare.py gen WORK
scripts/bench-compare.py run --base OLD --new NEW --result R.json WORK/* \
    --measure instructions,resources,syscalls --jobs 4
```

On a quiet machine, leave out `--measure` and `--jobs` for interleaved
times against a control.

Generated C++ programs, millions of instructions before -> after. The edits
relink with `--incremental` after a change to one function's length.

| Link | Cold | First `--incremental` | Null | Edit |
|---|---:|---:|---:|---:|
| ELF x86-64, 1 object | 1.75 -> 1.76 (+0.5%) | 1.9 (-0.2%) | 1.54 (+1.5%) | 2.3 (+1.7%) |
| ELF x86-64, 20 objects | 4.1 (+0.8%) | 5.9 -> 6.0 (+1.1%) | 1.6 (+1.6%) | 3.0 -> 3.1 (+4.0%) |
| ELF x86-64, 300, `-g` | 140.8 -> 141.9 (+0.8%) | 228.4 -> 229.7 (+0.5%) | 2.6 (+1.9%) | 15.4 -> 16.3 (+6.2%) |
| ELF x86-64, 300, GC | 65.1 -> 62.8 (-3.5%) | 134.0 -> 131.6 (-1.8%) | 2.6 (+1.9%) | 14.0 -> 13.3 (-5.4%) |
| ELF AArch64, 300, `-g` | 182.6 -> 181.4 (-0.7%) | 276.2 -> 274.4 (-0.7%) | 2.6 (+1.8%) | 21.9 -> 22.2 (+1.1%) |
| ELF AArch64, 300, GC | 69.0 -> 66.9 (-3.1%) | 134.4 -> 131.9 (-1.9%) | 2.6 (+1.9%) | 14.3 -> 13.4 (-6.6%) |
| Mach-O ARM64, 300, `-g` | 392.8 -> 391.3 (-0.4%) | 664.9 -> 666.8 (+0.3%) | 3.2 -> 3.3 (+1.4%) | 61.4 -> 62.4 (+1.6%) |
| PE MSVC style, 20 objects | 4.7 -> 4.5 (-4.6%) | 18.6 -> 16.9 (-8.9%) | 1.6 (+1.7%) | 6.6 -> 6.2 (-6.6%) |
| PE MSVC style, 300, `/debug` | 417.6 -> 394.3 (-5.6%) | 887.6 -> 869.7 (-2.0%) | 7.5 -> 7.4 (-1.3%) | 78.9 -> 73.0 (-7.5%) |
| MinGW, 20 objects | 7.1 -> 7.4 (+3.5%) | 22.5 -> 24.4 (+8.4%) | 1.6 (+1.8%) | 7.7 -> 7.9 (+3.5%) |
| MinGW, 300, `-g` | 373.2 -> 352.7 (-5.5%) | 1,251 -> 1,261 (+0.8%) | 2.2 -> 2.3 (+2.3%) | 1,268 -> 92.1 (-92.7%), now a patch |
| Wasm, 300, `-g` | 253.6 -> 251.6 (-0.8%) | 337.9 -> 309.3 (-8.4%) | 2.7 -> 2.8 (+1.6%) | 348.5 -> 322.1 (-7.6%), in full |
| Wasm `-r`, 300, `-g` | 468.6 -> 464.8 (-0.8%) | 844.9 -> 534.6 (-36.7%) | 2.7 (+0.9%) | 776.2 -> 546.5 (-29.6%), in full |

ELF links in GNU mode are within 0.6 points of those in LLD mode. Real programs:

| Program | Cold | Null, `--incremental` | Edits |
|---|---:|---:|---|
| Mold, `-g` (C++, 1 GB) | +2.6% | +5.8% | a string: -95.6%, now a patch |
| ripgrep, ELF x86-64, dev | -0.8% | +3.9% | a constant or message +14%, a body -2.8%, others level |
| ripgrep, ELF AArch64, dev | -2.3% | +3.8% | a constant or message +16%, others -1% |
| ripgrep, ELF x86-64, release | -1.4% | +3.1% | level (-0.2%), in full |
| ripgrep, Wasm, dev | -1.8% | +0.9% | a body or function +2.5%, its revert +5.2% |
| ripgrep, Mach-O and MinGW | -0.2%, -1.3% | +0.8%, +2.4% | |
| OpenSSL, SQLite, Zstandard, Swift and others, Mach-O | -0.2 to +1.4% | -0.3 to +4.8% | |
| SQLite and Zstandard, MSVC style | +1.1%, +3.0% | link in full | |

With four threads, cold links of the 300 objects take 2.9% fewer instructions
overall: from -11.8% (MSVC style with GC) to +1.1% (Wasm, `-g`).

- **Routes**: no edit that was patched before links in full now. Newly
  patched: edits of MinGW programs with `-g` or GC, Mold's and Clang's strings.
  By default the second link of a MinGW program with `-g` is one more full link,
  which prepares the patches.
- **Peak memory** of ELF cold links is 1.6 to 4.5 MB higher (38 -> 42 MB for
  300 objects with GC), of others up to 6.5 MB. In the ELF links it is Bald's own
  program file, which the system can drop, not memory that Bald allocates.
  Wasm `-r` with `-g` needs 15% less, and MinGW's edits of 300 objects 70 to 76% less. Of the
  large programs, cold links of Clang and Mold are level (+0.1%).
- **System calls** are level in ELF, Mach-O and Wasm links. PE links make up to
  14% more: they ask once more for the size of each input, to bound huge pages.
- **Output**: links without `--incremental` are as large as before. Incremental
  ELF outputs are 30 to 89% smaller where they are small (`933f8e4351`), and
  MinGW ones with `-g` 11 to 35% larger, as patches now need room there.
- **Cache**: 30 to 33% smaller for PE with `/debug`, 78 to 83% for large `-r`
  outputs of Wasm, up to 6% larger for MinGW, level for ELF and Mach-O.
- **Bald itself** grew from 100.3 to 111.7 MB (stripped).

`963646279a` stops PE links over an existing output from starting a thread
for each CPU as they end: 51 -> 29 MB for 522 small objects (26 before the audits).
Its other links were counted again on a third of the programs and are as above.
It includes `dc605b9f35`: by default a first Wasm link leaves no room for
patches (-25%, and the output a third smaller), and the second one is a full
link which does.

The generated programs were counted again for `7ac82222b2`, after the third review
on 25 December, against the same `0436a4e432` and with the same machine and options.
The changes of ELF, Wasm and Mach-O links are within 2 points of those in the table
above, and no edit that was patched before links in full. Cold PE and MinGW links
of 300 objects take 14 and 17% more instructions than at `c54505df23`:

| Link | Cold | First `--incremental` | Edit of a body |
|---|---:|---:|---:|
| PE MSVC style, 20 objects | 4.7 -> 5.0 (+4.4%) | 18.6 -> 18.4 (-1.2%) | 6.4 -> 6.5 (+2.1%) |
| PE MSVC style, 300, `/debug` | 418.1 -> 450.3 (+7.7%) | 874.8 -> 961.2 (+9.9%) | 79.3 -> 74.5 (-6.1%) |
| MinGW, 20 objects | 7.1 -> 8.2 (+15.4%) | 22.6 -> 25.4 (+12.4%) | 7.8 -> 7.6 (-2.3%) |
| MinGW, 300, `-g` | 373.2 -> 412.5 (+10.5%) | 1,251 -> 1,366 (+9.3%) | 1,268 -> 94.6 (-92.5%) |

That came before `f395376f90`, whose cold links count the same as now (within 0.1%).
It was not bisected. Two commits in that range, `3dd0ee6ed5` and `f5c188157c`, may be
the cause: they changed how PE links are planned, and report shorter times for large
programs.

What cost time, what was made faster and what stays is in
[performance-notes.md](performance-notes.md#slowdowns-of-the-audits-of-23-to-25-december-4-core-cloud-vm-2026-12-25).
Instruction counts do not show the cost of mappings, locks and idle threads.
Thread scaling and the time of parallel links need the quiet machine.

## Incremental coverage and cold setup costs

Measure cache-disabled, cache-producing, null, edited warm and declined paths
separately; do not average a warm regression away with other wins.

`scripts/bench-relink-vs-cold.py` compares incremental latency against a
cache-disabled full link in the same binary, since candidate/baseline parity
cannot catch a path that was already slower than a full link:

```sh
python3 scripts/bench-relink-vs-cold.py --bald /path/to/candidate \
  --baseline /path/to/baseline --work /new/scratch/directory \
  --json /path/to/report.json --rounds 32 --bytes 65536
```

Exit 1 flags an incremental/cold interval entirely above 1; exit 0 is not
proof of parity. Intervals are unadjusted across cases.

New incremental coverage may justify a small cold setup cost above the usual
1.5% threshold after feature-specific review (absolute and relative cost,
newly patchable cases, warm benefit, profile); there is no blanket allowance.
`scripts/incremental_perf_policy.py REPORT.json` classifies such ratios (exit
0 pass, 1 regression, 2 cold setup review).

### Cross-link edit loops on Linux

`scripts/bench-linux-cross-relink.py WORK --result R.json` times Mach-O and
MinGW relinks after source edits. WORK is a `scripts/prepare-linux-cross.py`
directory; the script rebuilds ripgrep from its source with Cargo (release,
the full-link workload's profile, and dev) through cumulative edits of
`crates/core/main.rs` and records each build's link as an edit workload
(`<workload>-edits`, `<workload>-dev-edits`; `--edits DIR` puts them
elsewhere). Each step renames the rewritten objects into place and relinks
the same output; the arms are Bald's default, `--incremental`,
`--no-incremental` (all with the cache on) and the reference LLD, and each
Bald sample keeps its `--stats` outcome (patched, or in full and why).

First results (2026-12-11, EPYC 9454P, 24 pinned CPUs of a busy host,
medians of 5 rounds, ms; "before" is `8b26d38f12`):

| Workload, step | Bald default before | after | `--no-incremental` | LLD |
|---|---:|---:|---:|---:|
| Mach-O release, edits (patched) | 62.6-63.4 | 41.7-42.9 | 34-36 | 72-74 |
| Mach-O release, added function (declined: `__const` full) | 72-73 | 65-67 | 35-38 | 75 |
| Mach-O dev, edits (patched) | 20.8-21.6 | 22.5 | 11-69 | 157-174 |
| Mach-O dev, added function (CGU set changed) | 88-90 | 81-93 | 65-69 | 167-170 |
| MinGW release (`-O1`: full links), `--incremental` | 77-81 | 55-61 | 41-44 | 127-142 |
| MinGW dev, edits (declined: `--gc-sections`) | 115-141 | 71-80 | 59-60 | 201-219 |

Rust release edits change nearly every codegen unit of the crate (ThinLTO's
`.llvm.<hash>` names move), so a Mach-O patch replaces most of the program
and still loses to a full link. Dev builds patch in ~22 ms. An edit that
changes rustc's set of codegen units fails the positional rename proof
(`the cached input manifest is invalid or incompatible`) and links in
full; MinGW patches with `--gc-sections` decline unless the narrow patch
applies.

Second pass (2026-12-11, same host and harness, medians of 3 rounds, ms;
"before" is `c7d7ae860d`; `--no-incremental` is after, and gained too: its
Mach-O dev full links took 58-61 ms before):

| Workload, step | Bald default before | after | `--no-incremental` | LLD |
|---|---:|---:|---:|---:|
| Mach-O release, edits | 39.2-39.5 | 34.0-34.8 | 27 | 68-73 |
| Mach-O release, added function, revert | 50-59 | 34.1-35.0 | 27 | 69-74 |
| Mach-O dev, edits (patched) | 22.3-23.8 | 21.8-22.5 | 12-48 | 161-169 |
| Mach-O dev, added function, revert | 86-93 | 58-61 | 47-48 | 167-169 |
| MinGW release, default (full links) | 34.4-34.9 | 34.4-35.2 | 34-37 | 126-141 |
| MinGW dev, edits | 67-76 | 65-71 | 57-60 | 184-214 |

A full Mach-O link on Linux writes over the previous output's file; it
used to empty it to zero bytes, which on ext4 (`auto_da_alloc`) flushes
the file synchronously when it is closed (10-14 ms for ripgrep's 10.5 MB
incremental image). It now truncates to one byte, which the header
overwrites. A Mach-O patch whose changed objects held more than 15% of the
image's placed code now declines before placement, so release edits link
in full at once. The rest of the gap to `--no-incremental` is the
incremental layout itself: a 70% larger image (code slots, reserves) to
lay out, hash and write, ~7 ms on the release link. MinGW GC patches now
check the image digest after their per-object proofs, and decline before
reading anything when codegen units were added or removed; what is left is
the fast-relink probe (~3.5 ms, which null relinks need), reading the
changed inputs and the incremental full link's replanning records. Making
Rust MinGW edits patchable needs a re-placing patch that proves the GNU GC
live set.

Third pass, Mach-O dev patches (2026-12-11, same host and harness, 24
pinned CPUs, medians of 10 samples per step, ms; "before" is
`573643526d`; release edits link in full and did not change):

| Step (dev edits) | Bald default before | after |
|---|---:|---:|
| message | 23.4 | 16.3 |
| same-size constant | 23.0 | 16.0 |
| longer body | 23.3 | 17.9 |
| added function | 30.9 | 25.0 |
| revert | 30.7 | 23.8 |

The link-edit rebuild read the current directory once per renamed
object (rustc renames every codegen unit, so twice per unit); the
patch overlay mapped the old image only on Darwin; the signer hashed
from a fresh thread in Rayon's global pool, which it had to start; and
replaced symbols were appended to the end of their part of the symbol
table, moving every entry after the first change, so 217-311 more pages
were hashed and written. Linux also hashed renamed unchanged inputs in
pieces while Darwin mapped each: forcing the mapping route on Linux cost
2.2-5 ms per patch, about the verdict an M4 spends before a patch. Hashing in pieces
on Darwin too waits for a measurement on the Mac.

Mach-O codegen-unit churn (2026-12-11, same harness, 10 interleaved
single-round pairs, medians, ms; "before" is `3259c8e134`): an incremental
link keeps its argument hashes' record (`bald_elf_replace_churn::exchange`),
and a relink whose command line differs only in rustc's codegen units goes
to the incremental patch, which removes the units that are gone and adds the
new ones (`bald-macho-incr-churn`). Dev added function 57.0 -> 28.0 and
revert 55.8 -> 26.6 (paired ratios 0.465, 0.476; `--no-incremental` 45-46),
both patched; other steps within noise. Release added-function edits still
decline on the placed-code share.

Spaced and resting attempts (2026-12-11): this harness replays each round
from a fresh cache, so history-driven policy never shows in it. Replaying
the edit steps six times in a row on one cache per arm (36 edits, 3 rounds,
interleaved), Mach-O and MinGW patches now use the ELF re-placing patch's
spacing record (`bald_elf_replace_spaced::attempt`): after three costly
refusals the next links are not tried, from five they rest (linked without
the incremental layout, as `--no-incremental`), retrying with back-off.
Sum of medians per six-edit cycle, ms, cycles 1-6:

| Workload | Bald default before | after | `--no-incremental` |
|---|---|---|---|
| Mach-O release | 164 167 164 162 164 162 | 163 160 162 144 129 129 | 128-131 |
| MinGW dev | 375 423 430 428 430 431 | 378 421 412 385 382 393 | 372-396 |

Resting starts at the 20th-22nd edit; each retry (every 17, 33, then 65
links) pays one attempt and, for MinGW, one incremental link that records
its patch state from scratch (~120 ms). Mach-O dev keeps patching (no
change); its revert declines every 12th edit with `__TEXT,__const has no
room left` (65 ms), the reserves a run of patches drained.

Later the same day: codegen units that come and go drained that Mach-O
room (each add-function/revert moved a 29 KiB constant into fresh room).
Patches now reuse the gone units' slots. A long run of patches also doubled
the state's reference lists at each patch, which the full link every 18th
edit had hidden; that is fixed too. A refusal for what the edit is (a Mach-O
size-policy decline, a MinGW `--gc-sections` live-set decline) is now tried
once more at once and, if refused again, the links rest: resting starts at
edit 3-4. Same harness, 3 rounds, total of the six cycles (ms):

| Workload | before | after | `--no-incremental` |
|---|---|---|---|
| Mach-O release | 890 | 820 | 780 |
| Mach-O dev | 944 | 870 | 1318 |
| MinGW dev | 2339 | 2243 | 2224 |
| MinGW release | 1228 | 1227 | 1221 |

The retry link after a MinGW rest measured ~68 ms here (rest links ~61),
not ~120.

The relink fuzzers double as a latency screen:
`BALD_RELINK_FUZZ_TIMING=FILE` records each step's cached and cache-disabled
link, and `scripts/relink-fuzz-timing.py FILE` reports per-verdict ratios
(see [scripts/README.md](../scripts/README.md#relink-fuzzing)).

### Mach-O edit loops on macOS

The same harness runs natively on a Mac
(`scripts/bench-linux-cross-relink.py WORK --result R.json`, after
`scripts/prepare-linux-cross.py WORK --only aarch64-apple-darwin --build`):
ripgrep links against the real SDK, ld64's `-dependency_info` lists each
link's inputs in place of strace, and Apple `ld` is a fifth arm.

2026-12-11, Apple M4 (4P+6E), macOS 26.1, Bald `03c6b3468b`, Apple `ld`
1230.1, `ld64.lld` 23.1.0, medians of 5 rounds, ms (publish job paused):

| Workload, step | Bald default | `--incremental` | `--no-incremental` | `ld64.lld` | Apple `ld` |
|---|---:|---:|---:|---:|---:|
| release, clean link | 24.5 | 17.3 | 16.7 | 48.9 | 33.8 |
| release, rebuild without changes | 5.2 | 5.0 | 5.0 | 48.3 | 33.1 |
| release, edits (declined: placed-code share) | 19.1-19.5 | 19.1-19.5 | 16.8-17.2 | 48.4-48.6 | 33.1-33.9 |
| dev, clean link | 30.8 | 30.7 | 29.5 | 84.8 | 54.2 |
| dev, rebuild without changes | 10.7 | 10.8 | 10.0 | 85.2 | 54.6 |
| dev, message (patched) | 20.2 | 20.3 | 29.7 | 85.0 | 56.2 |
| dev, same-size constant (patched) | 18.0 | 17.7 | 9.6 | 84.4 | 53.3 |
| dev, longer body (patched) | 21.3 | 21.2 | 29.6 | 84.7 | 55.9 |
| dev, added function (patched) | 24.6 | 24.2 | 29.3 | 84.8 | 55.1 |
| dev, revert (patched) | 21.7 | 21.6 | 28.5 | 84.1 | 57.1 |

Every dev edit patches, 1.2-1.5x faster than a full link, including the
added function and revert, whose codegen units change. Release edits
replace 34-36% of the placed code, so the patch declines and the
incremental full link is ~2.3 ms (14%) slower than `--no-incremental`, as
on Linux. The same-size constant edit is the exception: `--no-incremental`
relinks it with the relink cache's plain-byte patch in 9.6 ms, but the
incremental default places it (18 ms), since the earlier placed patch
cleared the plain coordinates. A dev patch spends 6-9 ms loading its state
(`patch-load`) and 5.3 ms rewriting the link-edit tables on about one CPU
(`patch-linkedit`); placing and relocating take under 1 ms.

2026-12-12, the same Mac at `92e5602b00`, after the APFS generation stamps
(`a226b77519`), plain patches after placed ones (`db1e2145e2`) and the
Linux session's patch speedups (`5b56b2d9b1`..`ebe68c1edf`); same tools,
medians of 5 rounds, ms (publish job paused):

| Workload, step | Bald default | `--incremental` | `--no-incremental` | `ld64.lld` | Apple `ld` |
|---|---:|---:|---:|---:|---:|
| release, clean link | 26.2 | 17.5 | 17.1 | 49.4 | 35.2 |
| release, rebuild without changes | 5.4 | 5.4 | 5.2 | 48.4 | 33.9 |
| release, edits (declined: placed-code share) | 19.0-19.2 | 19.1-19.3 | 16.5-16.7 | 48.6-49.0 | 33.6-34.4 |
| dev, clean link | 32.1 | 32.2 | 33.1 | 85.7 | 56.6 |
| dev, rebuild without changes | 9.4 | 8.8 | 8.6 | 86.0 | 55.9 |
| dev, message (placed) | 13.9 | 13.6 | 29.8 | 84.8 | 55.2 |
| dev, same-size constant (plain) | 9.7 | 9.4 | 7.6 | 83.9 | 55.9 |
| dev, longer body (placed) | 15.2 | 15.2 | 29.9 | 86.6 | 54.7 |
| dev, added function (placed) | 19.1 | 20.0 | 29.5 | 85.6 | 56.0 |
| dev, revert (placed) | 16.7 | 16.4 | 28.7 | 84.8 | 56.4 |

Dev edits now relink 1.5-2.1x faster than a full link, and 4-6x faster
than Apple `ld`; the same-size constant takes the plain patch again. Its
phases (`--stats`, medians of 10): `patch-load` 7.2 ms on one CPU,
`patch-link` 1.2, `patch-linkedit` 1.0, `patch-tables` 0.7, `patch-place`
0.4, `patch-sign` 0.2 (function and revert: 1.3-2.0 ms each for place,
tables, linkedit and link). Most of `patch-load` is proving the inputs
twice: the relink probe (`foreign_relink_within`) and the codegen-unit
churn path (`foreign_relink_manifest`) each run `prove_inputs`, which
stats and reads the write generation of all ~260 inputs. Release edits
still decline, 2.4 ms (14%) slower than `--no-incremental`.
