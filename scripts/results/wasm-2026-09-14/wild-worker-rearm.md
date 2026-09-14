# Worker partial-wakeup repair and parser experiments

A deterministic worker-state bug explains a mechanism for the instruction
spikes seen during recent parallel measurements. After a jobs-counter change,
all wait policies reset to 32 rounds. The four-round policy therefore skipped
its sleep-announcement step and kept comparing a dummy counter, repeatedly
searching until a job or latch completion ended the wait. The wide policy
repeated 224 unnecessary ready rounds. Source `ddd21ec0` restores each policy's
own threshold before refreshing its counter.

Three deterministic tests publish a job between announcing sleepiness and
registering as asleep. Before the repair, normal passes, short fails with
32 instead of 4, and wide fails with 32 instead of 256. Afterward all 105 Rayon
unit tests pass, including threaded/nested wakeups, as do 89 Wasm unit tests.
The normal wait threshold and latch/condition-variable synchronization remain
unchanged; the fix passes the selected threshold through the existing sleep
helper.

## Measurements and limits

Four ordinary experiments use frozen source-978 baseline
`/tmp/bald-wasm-frontier-validation-plain.cok9tc_6/validation-plain`.
Each has 50 paired rows with eight elapsed/instruction samples and two RSS
samples. Every trial passes 185 integration checks (nine skips), 46 GC32,
46 GC64 and 2,694 malformed-input comparisons. All output identities,
runtime preflights, sample/median and counter checks pass. The one instruction
guard failure is retained.

| Trial | Maximum instruction ratio | Decision |
|---|---:|---|
| Retain only duplicate aliases in parallel name construction | 1.00240562 | Select optimized evaluation |
| Adapt unresolved-name updates to the smaller set | 1.06996289 | Do not select; mostly-dead8 guard fails |
| Inline checked two/three-byte LEB32 decoder | 1.00468024 | Select optimized evaluation |
| Repair partial-wakeup thresholds | 1.00126273 | Keep bug fix; optimized evaluation next |

Duplicate-only alias storage preserves canonical input IDs and the existing
compaction path while avoiding a mapping allocation/write for every unique
name. Tail parallel instructions fall 0.44–0.52%; elapsed results are mixed.
Pulldown8 changes 12.355 → 11.862 ms, while ripgrep8 changes
29.349 → 29.744 ms. This differs from the rejected compact borrowed name store;
owned/borrowed string representation is unchanged.

Adaptive unresolved-name updates traverse the smaller of a selected member's
definition set and the unresolved frontier. This removes the earlier tail
instruction regression; ripgrep8 instructions fall 0.42%. Mostly-dead8 still
fails the guard at 1.0699628939086088. This binary predates the worker repair.
It is not retroactively accepted or included in the next combined build.

Inlining the existing checked multibyte u32 path leaves its general decoder
and errors unchanged. Tail instructions fall 1.6–1.7% at every width, ripgrep
about 0.8%, and pulldown about 1%. Tail automatic changes 34.644 → 33.435 ms;
ripgrep1 changes 48.902 → 48.208 ms, while eight changes 30.573 → 30.858 ms.
The expanded unit suite is not needed for this code-generation-only change;
all 89 existing Wasm tests and full correctness pass.

With the worker repair alone, ripgrep8 changes 30.632 → 29.564 ms. Its before
instruction series includes three samples above 506 million, versus roughly
404 million in the fixed binary's entire eight-sample series. Both series are
retained. Tail8 changes 33.127 → 33.714 ms and automatic
34.418 → 35.540 ms, so a general elapsed improvement is not established.
The maximum instruction ratio across 50 rows is 1.0012627336229427.

A diagnostic run preceding the repair uses the performance governor and a
one-million-instruction sampling period for 16 mostly-dead8 links per arm.
Low runs contain approximately 78 million sampled instructions and no sampled
work-search runtime. High runs contain 92–96 million, including roughly
12–16 million attributed to deque/epoch operations, work search and sleep.
These are sampling estimates, not exact per-thread counters; the requested
per-thread reports contain no counter rows. The profile motivated the source
inspection and deterministic regression test. The earlier finer-period profile
under the restored governor did not reproduce the largest spikes. Neither
profile overrides an acceptance guard failure.

Prior parallel A/A elapsed spread still limits small timing claims; the repair
does not establish a new calibration. Timing remains isolated from builds,
correctness, diagnostic profiling and archiving.

Source `cc29d056` combines the worker repair, duplicate-only aliases and decoder
inlining. It passes 89 Wasm units; the identical repaired Rayon source passes
105 units. Fixed-corpus PGO is pending, followed by full correctness/publication,
56 paired before/after rows and 54 supported paired Wild rows. Three Wild gaps
remain on the prior optimized checkpoint: ripgrep8, ripgrep automatic and tail
automatic. No new Wild win is established by these ordinary experiments.
Acceptance fixtures remain held out and no global profile is promoted.

`wild-worker-rearm-records.tar.gz` contains 12 benchmark records / 200 rows,
four frozen candidates and baseline identities, source patches, build/unit/
correctness logs, raw samples, the failing regression test and diagnostic
reports. Binary executables, build trees and raw perf files are excluded.
Readback verifies all records and identifies the one adaptive-frontier guard
failure. Size: 1,264,939 bytes. SHA-256:
`92705f7597af7f2a8025a2631095a992e68769349f6551160df8ab71ae26717a`.
