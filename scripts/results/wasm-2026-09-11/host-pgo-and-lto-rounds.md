# Host PGO and avoiding redundant Wasm LTO (2026-09-12)

Follow-up to [the comprehensive audit](comprehensive-lto.md). The objective is
repeatable elapsed-time wins across workloads, defaults and useful competitor
tuning, without reducing application optimization. This remains a single-host
investigation, not a world-fastest claim.

## Backend build

The pinned Emscripten LLVM 22 source is unchanged. LLVM itself is built with
Clang 18, host ThinLTO and IR profile-guided optimization; the linked application's
optimization flags are unchanged. The production SDK builder now accepts these
opt-in settings and fingerprints the profile and build choices in its SDK stamp.
It rejects reuse with a different identity. Its default remains an ordinary,
uninstrumented build.

Training uses Lua/zlib wasm32 full/ThinLTO at one/four threads, plus a separate
C++ regex/container program in wasm32/64 full/ThinLTO. All twelve training
executions pass. The C++ iostream/vector timing fixture and JSON application are
excluded from training. Lua/zlib wasm64 test a different target width of training
applications, not wholly unseen applications. C++ runtime libraries overlap.

The merged Clang 18 IR profile has SHA256
`4d55280e6a8c88eeaf0f8baee3afa201db674517b68d88f8905673370d7d2530`.
The optimized SDK build uses `-Werror=profile-instr-out-of-date` and succeeds.
Use an absolute linker path, `/usr/bin/ld.lld-18`: Clang does not accept the
versioned executable name as a `-fuse-ld` identifier. Instrumented packages are
training tools, not distributable release packages.

Host ThinLTO alone saved roughly 3–7% in the four-row C++ screen and did not close
the eight-thread ThinLTO gap. Adding PGO produced the following initial medians
with the unchanged Rust release binary:

| C++ case | Old Bald | PGO Bald | SDK LLD |
|---|---:|---:|---:|
| Full, 2 threads | 1278.87 ms | 1027.89 ms | 1247.21 ms |
| Full, 8 threads | 1247.64 ms | 1014.13 ms | 1254.12 ms |
| Thin, 2 threads | 929.70 ms | 762.04 ms | 920.03 ms |
| Thin, 8 threads | 883.18 ms | 714.05 ms | 821.18 ms |

Three samples per metric, two warmups and two RSS samples; CPUs 24–31, matched
thread counts, warm files, fresh output and no persistent cache. Instruction
counts fall about 22%; peak RSS rises modestly against the previous Bald backend
and remains below LLD. All Bald output bytes match the previous build and all
runtime checks pass. Stock LLD's ThinLTO latency varies between screens; these
numbers alone are insufficient to claim a decisive lead over a tuned LLD.

## Wider applications revealed repeated compilation

PGO alone did not generalize to a broad win. Lua64 full/ThinLTO took
3859.00/1600.70 ms versus LLD's 2335.55/985.24 ms; JSON32 took
4172.84/2444.20 ms versus 2441.94/1344.22 ms. Zlib64 already won both modes.
The losing rows are retained in the evidence, not discarded.

Phase traces and archive-extraction reports establish two avoidable LTO rounds:

- Lua discovers bitcode math helpers after code generation. The optional,
  version-matched metadata reader now exposes LLVM's own runtime-symbol list.
  Rust reuses the existing ordered archive selector to preselect bitcode
  providers. It does not skip earlier native providers or turn extraction hints
  into permanent user roots. Older readers retain their fallback behavior.
- JSON extracts native runtime helpers. The previous invalidation test matched
  any IR symbol, including declarations. A native arrival now only invalidates
  LTO when it can affect a bitcode definition's visibility or resolution.
  Satisfying a declaration alone does not require recompilation.

`79eb0b79` commits both fixes. Lua64 and JSON32/64 now show one worker round in
both LTO modes. These are diagnostic traces, not timing samples. No optimizer
pass, verification level, allocator or thread default was weakened or changed.

## Correctness controls

The candidate passes 48 Rust unit tests, strict all-target clippy for the three
changed crates, differential metadata tests with the real LLVM 22 reader,
wasm32/64 full/ThinLTO archive-order tests, wrapping and lazy-archive tests,
60 resolution-stress executions and 24 duplicate controls. Worker/reader builds
succeed against LLVM 18 and LLVM 22. The new reader extension is optional;
older packages are still loadable.

Package relocation/runtime validation and 52 links in an isolated empty root
pass, including both entry points and negative output-preservation controls.
The intentionally late-definition fixture still requires two LTO rounds, with
identical old/new bytes. Full, cold ThinLTO and warm ThinLTO control medians stay
effectively flat; warm-cache object hashes and modification times are unchanged.

During training, changing Emscripten's compiler path triggered a sanity-check
reset of its scratch generated-library cache. The 102 previously fingerprinted
archives/objects were rebuilt and verified byte-for-byte before further timing.
Additional wasm64 application libraries were built before their matched
comparisons. Subsequent driver invocations explicitly skip that sanity reset;
each application comparison fingerprints and checks its actual library inputs.

## Post-fix application screen

The one-round candidate wins all eight fresh-link application rows against stock
SDK LLD at four threads. Three samples per metric, two warmups, two RSS samples:

| Case | Bald | SDK LLD |
|---|---:|---:|
| Lua64 full | 2124.59 ms | 2333.79 ms |
| Lua64 thin | 921.17 ms | 987.86 ms |
| zlib64 full | 595.27 ms | 650.43 ms |
| zlib64 thin | 276.36 ms | 280.52 ms |
| JSON32 full | 2310.28 ms | 2441.86 ms |
| JSON32 thin | 1269.01 ms | 1349.90 ms |
| JSON64 full | 2331.84 ms | 2464.49 ms |
| JSON64 thin | 1272.98 ms | 1368.11 ms |

All runtime checks pass; outputs are smaller than LLD's. Algorithm changes alter
some Bald output hashes, so unlike the initial PGO-only screen this does **not**
claim byte equality against old Bald. The zlib improvement versus LLD hides a
regression against Bald's own previous fast path. Speculating about every runtime
helper nearly doubles that application's selected IR. `ef48dcf1` bounds speculation
to 64 KiB or half the already-selected IR, retaining ordinary late extraction
otherwise. A new matched zlib-only screen restores 398.63/172.02 ms full/thin,
versus LLD's 638.60/277.63 ms. The thresholds bound speculative work, not correctness.

## Warm-cache transport work

`ef48dcf1` also avoids a worker version subprocess by checking the digest of the
worker already validated during packaging, updates unresolved-reference state
incrementally, and serializes borrowed resolution maps. Legacy manifests retain
the version-probe path. `81030827` bundles worker inputs and outputs into one file
each, with checked byte ranges and original module identities/task order. Older
workers retain the per-file transport.

Four-thread C++ ThinLTO warm-cache medians in sequential screens:

| Candidate | Bald | SDK LLD |
|---|---:|---:|
| One-round closure | 131.61 ms | 52.15 ms |
| Reference/request cleanup | 105.25 ms | 46.74 ms |
| Input bundles only (prototype) | 89.03 ms | 46.00 ms |
| Input and output bundles | 81.01 ms | 46.53 ms |

Five samples per metric and two RSS samples; cache objects retain their SHA256
and modification times. Final output bytes remain identical per linker. Bundled
I/O's cold-cache screen is 692.67 ms versus LLD's 783.95 ms. Its warm peak RSS is
62,550 KiB versus LLD's 61,056 KiB; cold RSS is 124,062 versus 138,828 KiB.
The stages are separate screens, not an interleaved statistical comparison among
every historical candidate. The remaining warm-cache loss is substantial.

`b28a02c9` adds ordered resolutions. An eight-sample paired comparison tests
ordinary bundled I/O, ordered
resolution lists plus parallel metadata, and ordered lists with serial metadata.
Medians are 83.26, 75.63 and 75.70 ms respectively. The ordered-list change removes
about 45 million instructions (403.39 to 358.10 million) by omitting repeated
symbol names and map construction. It requires explicit worker and reader
capabilities; legacy and producer-upgrade paths retain named maps. Count and bit
range checks reject malformed positional requests. All three arms produce the
same bytes and leave cached objects unchanged.

Parallel metadata adds no measurable benefit here. Its prototype is preserved
in scratch but removed from the production candidate, including its new pool
dependency and cross-thread reader API. The final candidate passes 53 Rust unit
tests, package/isolated-root tests, resolution stress, LLVM 18/22 builds and
distributed ThinLTO controls. This is still about 29 ms behind the separately
measured SDK LLD warm-cache result, not a completed warm-cache win.

## Tuned competitors and defaults

Six samples per metric, two warmups, two RSS, eight physical CPUs allowed.
The bundled-I/O candidate uses ordinary allocation and beats process-local
rpmalloc-tuned SDK LLD in all four fresh-link C++ rows:

| Case | Bald | LLD + rpmalloc |
|---|---:|---:|
| Full, 2 threads | 1093.64 ms | 1183.20 ms |
| Full, 8 threads | 1114.64 ms | 1194.19 ms |
| Thin, 2 threads | 827.12 ms | 860.75 ms |
| Thin, 8 threads | 679.47 ms | 702.22 ms |

The raw screen also retains stock LLD and allocator-tuned Bald arms. No allocator
change is shipped. The narrowest lead is only about 3.2%, not a large margin.

With thread overrides and the Rayon environment removed, full LTO wins
1113.19 versus 1252.46 ms. ThinLTO still loses narrowly: Bald's fixed two-worker
default takes 816.80 ms versus LLD's 806.36 ms. Bald with explicit four/eight LTO
workers takes 680.02/686.73 ms. Default scheduling therefore remains unfinished.

## Remaining confirmation

The [subsequent defaults and worker-lifetime report](lto-defaults-and-teardown.md)
records the default-policy fix and its eight/32-CPU checks.

Further warm-cache work, default scheduling and a fresh application recheck are
in progress. A parallel metadata prototype passes correctness controls but its
first screen gives no clear end-to-end improvement (80.77 ms warm); it is not
committed as a production optimization. Its diagnostic input phase falls from
14.29 to 11.42 ms, but one phase trace is not a benchmark result.

These results do not establish a win on WASI's different LLVM revision, other
hosts or other object formats. The PGO backend is opt-in and the optimized
packages remain in scratch storage, not the default release distribution.

## Reproduction evidence

[Raw screens, build identity, merged training profile and replay helpers](host-pgo-and-lto-records.tar.gz)
retain the losing rows, every tuning arm, per-package binary/library hashes,
cache-object snapshots, representative profiles and the rejected parallel-reader
patch. The merged profile permits rebuilding the opt-in SDK without rerunning
training. Replay helpers reuse the existing isolated-link measurer and the
previously captured application/runtime tools; they are investigation scripts,
not a new production benchmark framework. Full SDKs, executable packages and
application captures remain under `/tmp/bald-wasm-hostlto.CvvsHG`; the small
evidence archive is not a standalone toolchain distribution.

Required two-round retirement controls retain identical old/new outputs. The
ordered-list candidate changes the full-LTO median from 388.80 to 387.87 ms and
warm ThinLTO from 26.26 to 24.73 ms; cached object hashes and modification times
are unchanged. These use three samples, not the eight-sample main warm A/B.
