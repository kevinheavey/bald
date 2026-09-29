# Wasm LTO defaults and worker lifetime (2026-09-12)

Follow-up to [host PGO and transport work](host-pgo-and-lto-rounds.md).
`628c9e49` removes the fixed two-worker default from Wasm LTO. It reuses the
link's existing bounded archive-pool width, including the environment override;
direct-only links use the common topology policy. Explicit `--thinlto-jobs` and
`--threads` retain precedence. No new scheduler or thread-count threshold is added.

Six samples per metric, two warmups, two RSS samples; warm files, fresh output,
no persistent cache. Default rows remove explicit worker controls and the Rayon
environment. The explicit four-worker arm is also an A/A control for the route
chosen by the candidate on this capture.

| Allowed CPUs | Default Bald | Explicit 4 | Explicit 8 | Default SDK LLD |
|---|---:|---:|---:|---:|
| 24–31 | 647.29 ms | 648.06 ms | 713.97 ms | 751.11 ms |
| 24–55 | 693.91 ms | 692.31 ms | 689.68 ms | 790.96 ms |

These are separate screens; the four/eight-worker crossover illustrates why the
absolute latencies must not be treated as a universal optimum. Both default
comparisons win. At 32 allowed CPUs, Bald's default peak RSS is 125,972 KiB versus
LLD's 206,578 KiB. Outputs remain identical across Bald's worker settings and all
runtime checks pass. The preceding fixed-default 32-CPU screen loses ThinLTO,
829.28 versus 790.62 ms, while its full-LTO row wins 1102.20 versus 1254.23 ms.

`10fed1a4` gives the one-request LLVM worker's completed compiler graph process
lifetime, following the policy already used elsewhere in Bald. The successful
worker lets the OS reclaim that graph, but still closes streams, prunes caches
and exits normally. Errors retain ordinary cleanup. It does not use `_Exit`,
which could discard instrumentation profiles.

An eight-sample paired warm ThinLTO comparison at four threads changes 75.59 to
73.91 ms and 358.19 to 353.29 million instructions. Both arms produce identical
bytes and leave cache objects unchanged. Package checks, 52 isolated links,
distributed/index-only ThinLTO, cache pruning, saved native objects and archive
fallback/order checks pass. A worker linked to the instrumented LLVM SDK still
writes a profile that LLVM 18 reads successfully (78,169 function records).

[Raw comparisons, package fingerprints and replay helpers](lto-defaults-and-teardown-records.tar.gz)
preserve these measurements. All use the opt-in PGO LLVM backend and ordinary
Rust release builds. The last matched SDK LLD warm-cache screens remain around
46–47 ms; a roughly 27 ms gap remains. Rust PGO, fresh broad application checks,
WASI's separate LLVM revision and additional hosts are not established by this
report. This is progress, not a comprehensive world-fastest result.
