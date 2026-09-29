# Closing the Wild gaps: first implementation round

This is progress toward competitive coverage, **not comprehensive leadership**.
The expanded [Wild comparison](wild-coverage.md) remains the baseline. In this
round Wild still wins the major code-heavy eight-worker cases.

## Changes and evidence

Inspection of Wild at `bfc64fd6da2812351e9b4047613cb2dbadcfa936`
(`libwild/src/wasm.rs` and `wasm_writer.rs`) shows independent object work
scheduled in parallel and data copied directly into pre-sized output slices.
No Wild source was copied into Bald.

Bald's profiles identify two separate problems. Its traced 16MiB data link
spends 25.1ms of 25.5ms in emission. Ripgrep spends 26.5ms in inputs and 31.0ms
in resolution. A user-cycle profile of eight ripgrep links attributes 28.2%
of samples to object parsing and 13.5% to function-body validation.

The production changes are deliberately limited:

- Emit ordinary active/passive DATA segments directly into the final byte
  vector, eliminating the section-sized staging allocation and payload copy.
  The position-independent combined-data path retains its previous encoding.
- Eager-only native links without stub dependencies resolve definitions
  directly, without building an archive-extraction symbol table that cannot
  discover any more inputs. LTO and lazy/stub closure retain their existing path.
- Parse consecutive eager native objects in the existing bounded worker pool.
  One object and batches below 256KiB stay serial. Input-kind boundaries are
  drained in order; results and diagnostics are consumed in input order, not
  worker completion order. Lazy archive selection is unchanged.

Full output validation and atomic publication remain enabled. This does not
add another executor, a cache, an unsafe parser, or a new benchmark framework.

## Plain-build attribution screen

Same-host, CPUs24–31, warm inputs, fresh output, eight alternating samples per
metric and two RSS samples. This screen uses the existing runtime-checked
multi-linker replay runner. Release builds have the same ordinary ThinLTO
profile and no Rust PGO. Tests/builds did not overlap this screen.

Eight-worker medians in milliseconds:

| Workload | Before | After | Wild dev | LLD22 |
| --- | ---: | ---: | ---: | ---: |
| Dense | 31.141 | 26.373 | 13.034 | 38.450 |
| Mostly dead | 31.402 | 20.703 | 12.521 | 51.135 |
| Many small | 18.229 | 16.247 | 14.154 | 29.054 |
| Debug-stripped | 36.465 | 28.488 | 13.344 | 44.350 |
| pulldown-cmark | 36.882 | 33.465 | 14.154 | 42.780 |
| Tiny | 2.074 | 2.112 | 3.272 | 7.231 |
| 16MiB data | 38.137 | 29.027 | 35.005 | 36.410 |
| ripgrep | 118.914 | 100.875 | 31.448 | 100.774 |

Do not call the data row a resolved Wild win: Wild measured around 21ms in
the separate data-only attribution campaign and the one-worker row here.
The earlier data-only campaign isolates the copy removal at eight workers:
39.586→30.057ms for 16MiB and 2.859→2.292ms for 1MiB. Its final ripgrep rows
overlapped compilation of the next candidate and are not acceptance evidence.
The plain-build screen above is the uncontended replacement.

The screen also retains the intermediate candidate (copy removal plus direct
eager resolution) and the previously accepted optimized Bald executable.
Those arms must not be silently substituted for the ordinary-build baseline.
Close differences, particularly tiny links, need the broader optimized check.

## Correctness

- 41 Rust unit tests pass, including canonical DATA encoding across LEB size
  boundaries, passive/active segments and 32/64-bit addresses.
- 178 LLVM18 differential integration tests complete successfully, with nine
  dependency-based skips. The new batch regression checks identical output at
  1/2/8 workers, trace order, first-error precedence and existing-output safety.
- The LLVM22-backend differential run has seven reference-linker/shared-module
  failures; it is retained as a failed run, not reported as a passing suite.
  Earlier test setup mistakes (LLVM22 bitcode with LLVM18 libLTO, then a backend
  filename supplied where a directory is required) are also retained in logs.

## Cross-linker run-order control

The first two refreshed-profile screens showed large alternating latency
steps, including for LLD. A three-arm control uses **the exact same old Bald
executable and arguments** on both sides of Wild. The slowdown follows the arm
immediately after Wild, not a particular Bald build. Strace shows no long
syscall; Bald's input, resolution and emission phases all slow down together.
Pinning that single-worker diagnostic to CPU24 removes the effect. CPU-state
and placement carryover is the working explanation; the precise hardware
mechanism has not been established.

The replay runner now offers `--sample-warmups 1`: one untimed same-arm link
before each elapsed-time sample. Both warmup and measurement remove the prior
output, and each starts a new process. No CPU governor or affinity setting is
changed by the runner. Instruction and RSS measurement remain separate.
This is an explicit, recorded option, not a silent change to older reports.

With that option, the identical-Bald control's medians differ by 0.03%, 0.50%,
0.50%, 0.24%, -0.13% and 1.92% across dense, mostly-dead and Rust collections
at one/eight workers. Six runner tests and the counter-gate test pass.
Eight timed samples plus one settling link per sample are enough to expose
this issue; increasing the old protocol to 128 samples would not remove its
systematic run-order effect.

The initial optimized-profile screens and their apparent regressions remain
recorded, but are not used to accept/reject a profile. The broader warmed
screen still shows carryover on some short workloads: one warmup is a useful
control, not a complete cure for this host's dynamic CPU state.

## Governor-controlled optimized screen

For this screen only, CPUs24–31 use the performance governor. All eight started
on `schedutil` and were restored to `schedutil`, with before/during/after and
restoration logs retained. No extra per-sample warmups are used here. An
identical-Bald control precedes the campaign. Some small run-order effects
remain even with this governor, so close multi-arm differences are not treated
as resolved regressions or victories.

There are **52 conditions**: all 19 supported workloads at one/eight workers,
plus dense, mostly-dead, many-small, Rust collections, tiny, 16MiB data and
ripgrep at two/default workers. Default removes explicit thread settings; it
does not promise eight actual workers. Eight samples per metric, two initial
warmups, two RSS samples, the same runtime/byte/hash/counter checks as above.
No builds, tests or profiling runs overlap these timed campaigns.

Eight-worker medians in milliseconds, comparing the previous optimized Bald
with the broader-profile candidate:

| Workload | Previous Bald | Candidate | Wild dev | LLD22 |
| --- | ---: | ---: | ---: | ---: |
| Dense | 25.892 | 21.538 | 11.249 | 31.405 |
| Mostly dead | 29.383 | 18.909 | 9.982 | 50.914 |
| Many small | 16.401 | 13.986 | 13.172 | 23.491 |
| Debug-stripped | 30.517 | 23.689 | 10.696 | 38.391 |
| Rust collections | 8.336 | 8.428 | 5.940 | 18.212 |
| Data segments | 1.404 | 1.445 | 2.473 | 5.535 |
| COMDAT | 4.160 | 4.081 | 4.520 | 11.757 |
| WASI zlib | 6.532 | 6.904 | 6.466 | 17.833 |
| pulldown-cmark | 19.373 | 19.180 | 10.469 | 34.780 |
| Tiny | 1.126 | 1.131 | 2.124 | 4.763 |
| 1MiB data | 2.860 | 2.426 | 3.530 | 6.289 |
| 16MiB data | 30.761 | 21.835 | 20.438 | 24.672 |
| Sparse archive | 6.497 | 6.114 | 5.232 | 15.826 |
| Dense archive | 20.510 | 19.748 | 11.409 | 22.127 |
| Function table | 4.947 | 4.679 | 4.689 | 9.665 |
| Constructors | 1.378 | 1.378 | 2.479 | 5.615 |
| Single-thread TLS | 1.814 | 1.739 | 2.781 | 6.217 |
| Shared memory | 1.154 | 1.166 | 2.288 | 5.394 |
| ripgrep | 87.900 | 79.831 | 26.481 | 100.438 |

The candidate has a lower median than previous Bald in 38/52 conditions and
than LLD22 in 52/52. **Wild still has the lower median in 31/52.** These are
descriptive screen counts, not 52 separately established statistical wins.
The 0.010ms function-table difference in particular is not a meaningful claim.

The large apparent regressions receive a separate 16-pair, Bald-only
confirmation, also under the performance governor. At one/eight workers,
candidate/previous medians are approximately 0.991/1.011 for Rust collections,
0.998/0.946 for WASI zlib, 0.992/1.009 for pulldown-cmark and 1.003/1.026 for
sparse archives. The multi-arm screen's large regressions do not reproduce;
the small higher medians remain unresolved, not erased or called speedups.

Independent audit recomputes medians, checks sample counts and counter running
time, verifies successful preflights and byte-identical outputs across both
candidates and previous Bald. All 60 primary/confirmation rows pass. The
largest candidate instruction increase is 1.13%, below the existing 3% guard.
The final optimized executable also passes 178 LLVM18 integration tests with
the same nine dependency-based skips.

## Build identity, records and next bottlenecks

Production change: `c6e32672`. The measured optimized executables are frozen
at that source, including the separately merged native-worker change
`9687a34b`. Later native-LTO work on `main` is not relabeled as measured.
The Rust source/toolchain key is
`4a445272dd67dd0bafceb67b5e967026082f0d38960ece38597315a7a1bded3c`.

Both profiles are freshly generated for that source. The initial profile
reuses the existing native-linker corpus and Wasm full/ThinLTO/native training.
The broader profile adds separate-sized synthetic fixtures (five objects ×
768 functions, five × 1152 mostly-dead functions, 48 × 64 small functions,
32/64-bit/debug/partial/shared variants, and a 96-element Rust collection
fixture). Synthetic training families overlap benchmark families, but the
training object files differ; ripgrep and pulldown-cmark are not training cases.
This is disclosed training coverage, not a claim of wholly independent domains.

The existing retention helper carries forward only unchanged function records.
Use flags are `-Cprofile-use=.../merged/broad-retained.profdata
-Clink-arg=-Wl,-z,pack-relative-relocs` with the ordinary release Cargo profile.
The global repository PGO profile and installed toolchains are **not promoted**.

- Broader candidate SHA256:
  `e2be9332b94aef4824816db3ee41d3903321a8cd3f52f58739fd3a873796d32f`.
- Initial candidate SHA256:
  `e60b64d1efbf9753e30eb445d8859d4c51a8c26547174ea7b3d76ab0b669891a`.
- Broader retained profile SHA256:
  `2d7deb59063e911c66524cddb386a4b6ae6c8d48e09e11a3296da349cc437673`.

[Raw records](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/wasm-2026-09-13/wild-gap-records.tar.gz) retain every screen, controls,
confirmations, tests (including failed setup runs), build/training identities,
both measured compiler profiles, training inputs, audit, syscall traces and
symbol-only before/after cycle reports. Raw sampled stack captures remain local
rather than being published. Benchmark inputs remain in the preceding
[coverage input archive](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz). Paths in manifests are original
scratch paths; restore/remap and re-fingerprint inputs when replaying elsewhere.
Archive SHA256:
`2a9a3888be7bac411bd937e791f5f560a233a9d2c62860e04edecfa99346d222`.

The final ripgrep cycle profile still attributes 27.7% to object parsing and
14.0% to function validation. These are sampled CPU-cycle shares, not serial
wall-time percentages. The next substantial work is reducing and parallelizing
remaining parsing/relocation/validation work, while preserving ordered archive
selection and malformed-input checks. The large-data path also still copies
the final vector into the output file, unlike Wild's direct mapped writer.
