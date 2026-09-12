# Comprehensive Wasm performance audit (2026-09-12)

Production baseline: `eb606c07`, including the corrected shared LLVM 22 backend
and metadata reader. This follows the [metadata improvement](lto-metadata-reader.md)
and [competitor comparison](linker-head-to-head.md). **No production optimization
or default change is shipped by this audit.**

## Completion bar

The objective is a clear, repeatable wall-clock lead, not parity or fewer retired
instructions. A two-thread comparison is insufficient. Test defaults and matched
thread budgets, ordinary native links, full LTO, cold/warm ThinLTO, wasm32/64,
partial-to-final links, and substantial C/C++/Rust applications. Preserve output
correctness and optimization quality; account for output size, application runtime
and memory. Give competitors the same cache conditions and useful tuning, rather
than selecting their slow settings. Extend to held-out applications and hosts
before making broad claims. Wasm results do not establish a ranking for the other
object formats.

Continue using short descriptive screens to reject candidates; reserve stronger
confirmation for surviving improvements. This audit uses the existing measurement
helper and captured fixtures, not a new production benchmark framework.

## Thread scaling exposes a gap

Warm input files, fresh output, no persistent ThinLTO cache, CPUs 24–31 (eight
physical cores on this EPYC host). Both linkers have the same allowed CPUs; explicit
rows set both `--threads=N` and `--thinlto-jobs=N`, and Bald's Rayon environment
matches N. Default rows remove all three controls. Full-LTO partitions remain at
their shared default of one: changing ThinLTO jobs does not partition full LTO.

Three samples per metric, two preflight warmups, one RSS sample. Instructions,
elapsed time and RSS are separate runs; arm order alternates. These are screening
medians, not confidence bounds or a universal ranking.

| Threads | Bald full | SDK LLD full | Bald thin | SDK LLD thin |
|---|---:|---:|---:|---:|
| 1 | 1257.50 ms | 1249.54 ms | 1721.71 ms | 1745.04 ms |
| 2 | 1278.28 ms | 1247.93 ms | 925.39 ms | 922.27 ms |
| 4 | 1255.15 ms | 1242.21 ms | 869.17 ms | 764.53 ms |
| 8 | 1246.77 ms | 1245.67 ms | 885.79 ms | 766.54 ms |
| Default | 1260.20 ms | 1251.42 ms | 910.69 ms | 769.75 ms |

ThinLTO loses by **13.69% / 15.56% at four/eight threads**, and **18.31% with
defaults**. Bald defaults its LTO worker to two threads. Raising that alone does
not close the gap: four/eight threads improve its time only modestly while raising
RSS. Do not call the earlier two-thread parity a comprehensive win, or attribute
the whole default deficit to the fixed worker count.

All arms pass Emscripten post-link and execute `answer=42`. Each linker's output
hash is stable across the thread sweep. Every hardware-counter sample reports
100% running coverage. This new sweep covers only the existing wasm32 C++ captures;
it does not extend the application or target coverage of earlier reports.

## Where the work goes

Separate `perf record -e cycles:u -F 997` profiles at two threads attribute 98.03%
of full-LTO user-cycle samples to the worker; ThinLTO attributes 97.01% to its two
LLVM compiler threads and another 1.50% to the worker's main thread. This is a
sampled CPU attribution, not a wall-time breakdown: it excludes kernel work and
waiting. Allocation/free routines are prominent individual symbols, but there is
no single hot leaf accounting for most of the work.

A scratch-only worker enables LLVM's existing time profiler and records module
hooks. At eight threads, libc++ `locale.o` has 986 defined functions and 14,032 IR
instructions after optimization, compared with 1,544 instructions in the next
largest optimized module in this fixture. It dominates the tail. Representative
stage marks put locale's import completion near 104 ms and codegen entry near
490 ms; its legacy codegen `OptModule` trace lasts about 390 ms. These instrumented
runs are diagnostic, not timed comparison samples. LLVM already schedules input
modules by descending bitcode size; locale is the largest selected libc++ member.

The explicit steady-clock hooks and LLVM profiler have different relative start
points; account for that offset when comparing their timelines. SDK Wasm LLD
rejects `--time-trace`, so no equivalent LLD JSON trace was
obtained. Its `-mllvm -time-passes` diagnostic is retained; the ordinary Bald worker
did not emit a corresponding pass-time report. Do not infer a matched per-module
LLD comparison from these files.

## Rejected allocator shortcut

Build the allocator already vendored in the pinned LLVM source, without changing
the installation:

```
clang-18 -O3 -fPIC -shared -DENABLE_OVERRIDE=1 -DENABLE_PRELOAD=1 \
  LLVM_SOURCE/llvm/lib/Support/rpmalloc/rpmalloc.c -pthread -ldl \
  -o SCRATCH/librpmalloc.so
```

The diagnostic sets `LD_PRELOAD` only for individual child commands. Both Bald
and LLD receive an allocator arm, alongside their normal arm. Nothing is installed
system-wide. Three samples per metric, two warmups, two RSS samples, CPUs 24–31.

| Case | Bald | Bald + rpmalloc | LLD | LLD + rpmalloc |
|---|---:|---:|---:|---:|
| Full, 2 threads | 1270.35 ms | 1216.58 ms | 1244.62 ms | 1183.83 ms |
| Full, 8 threads | 1240.96 ms | 1192.26 ms | 1253.74 ms | 1193.69 ms |
| Thin, 2 threads | 936.63 ms | 904.85 ms | 920.21 ms | 865.41 ms |
| Thin, 8 threads | 945.73 ms | 876.68 ms | 773.56 ms | 709.90 ms |

Bald gains roughly 3–7% elapsed time but uses roughly 18–31% more peak RSS.
LLD benefits as well. Each allocator arm retains its own linker's exact output
hash and passes runtime checks. This does not justify an allocator dependency or
an apparent victory obtained by comparing allocator-tuned Bald only to stock LLD.
No allocator change is shipped.

## Rejected first split-codegen prototype

A scratch worker keeps ThinLTO optimization unchanged, defers code generation for
modules with at least 10,000 optimized IR instructions, and then calls LLVM's
existing `lto::backend` with `CodeGenOnly` and four/eight partitions. It serializes
the optimized module so its LLVM context can safely outlive the ThinLTO task, then
reuses LLVM's existing module splitter and codegen pool. It deliberately excludes
cache, save-temps and index-only requests. This is an exploratory threshold and
incomplete routing policy, **not production-ready code**.

Three samples per metric, two warmups, two RSS samples:

| Threads | Bald | Split prototype | SDK LLD |
|---|---:|---:|---:|
| 4 | 868.17 ms | 780.93 ms | 745.57 ms |
| 8 | 879.40 ms | 876.08 ms | 829.96 ms |

Four-way splitting saves about 10%, but eight-way splitting loses almost all that
gain. Instructions increase by about 22% / 34%, and RSS by about 16% / 15%.
Serialization, cloning and repeated partition processing are substantial costs.
Output remains 366,514 bytes and executes correctly; the prototype's deterministic
output hash differs from normal Bald because partitioning changes ordering. No
broader semantic or application-runtime-performance equivalence is claimed.

This experiment does not establish a winning route. Preserve it for investigation
of the partition overhead; do not introduce an automatic production heuristic on
the basis of one fixture.

## Native shared-output warning

Eight samples per metric, two RSS, CPUs 24–25. Compare the frozen `d300b64a` binary
with the metadata release, including two separately labelled arms that execute
the identical new binary. Medians are 39.233 ms before, 39.168 ms after and
39.582 ms for the duplicate after arm. The identical binary's labels differ by
about 1.06%, larger than the before/after difference in this run. Instructions
remain effectively unchanged and all output hashes match.

The earlier small slowdown is not consistently reproduced, and the A/A control
shows that label/order noise is material at this scale. This weakens the evidence
for a native regression; it is not proof that every native timing is unchanged.

## Next performance work

1. Attack the large-module optimizer/codegen critical path. Measure a better-built
   LLVM backend (host ThinLTO/PGO, with held-out training inputs), without reducing
   the optimization of linked applications. Preserve the exact SDK producer
   identity and shared-reader arrangement.
2. Investigate partition cloning/serialization overhead before proposing a
   scheduling route. Any route needs thread-budget, memory, cache, debug and
   multiple-heavy-module controls, not just the successful four-thread row.
3. Revisit default LTO worker sizing once the wider path actually repays its
   resource cost; reuse Bald's existing topology policy rather than adding a
   separate scheduler.
4. Broaden real-application, wasm64 and cache-state comparisons, then confirm
   improvements against the fastest applicable competitor configurations.

[Raw reports, profiles, prototype sources and replay scripts](comprehensive-lto-records.tar.gz)
include input/backend/binary fingerprints. Scratch directory:
`/tmp/bald-wasm-comprehensive.UIQLRx`. Replay scripts use the previously retained
head-to-head helpers and captures. The installed metadata package is untouched;
none of the scratch workers or allocator experiments is installed or enabled.
