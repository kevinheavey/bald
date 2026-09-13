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
recorded, but are not used to accept/reject a profile. Updated competitive
numbers use the explicitly warmed protocol and are not mixed with old samples.

Raw records and refreshed-profile acceptance follow in the next update.
