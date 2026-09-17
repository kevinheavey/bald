## Publication status (2026-09-17)

The dated notes below record the development history. Candidate 30 is retained: full Wasm and native regression qualification passed; full RISC-V 29 passed, while candidate 30 has complete diagnostic coverage and focused external checks. Its full RISC-V qualification was interrupted. Four confirmed older-Bald Wasm losses remain, including two material cases. Probe 31 was rejected and reverted. See the published summary for current claims and limits.

# Optimization record (draft; qualification incomplete)

The current candidate keeps shared implementations for the two backends. The
bounded dense index lives in bald-ragged-table and serves both WebAssembly
indices and RISC-V relocation labels. Sparse and odd-address inputs retain the
hash fallback. RISC-V output relocation indexing uses the existing section
remapper and the same bounded storage.

RISC-V relaxation caches immutable high/low pairing information. A GP-only
section can reuse a prior deletion plan only after recomputing every target's
reachability in the current layout. CALL, alignment, absolute and TLS decisions
remain on the general path. Tests cover targets becoming reachable after other
sections shrink, collision handling, aliases and remapper backtracking.

Wide pools retain their requested worker count. Compact arena seeding uses the
actual selected width. A construction guard keeps newly spawned workers out
of empty searches until pool construction finishes. Tiny post-GC relaxation
plans stay serial; substantial plans use the existing symbol-assignment
batching rule, with enough tasks for available workers.

The latest Rayon changes reduce unsuccessful queue operations. The outer wait
loop drains local work before entering an idle search, and every executed job
returns to that outer loop. Only the owning worker can push into its local
queue. The inner search therefore checks broadcasts before calling the shared
local/broadcast pop helper. It also queries the existing synchronized injector
emptiness method before trying to steal injected work. Queue synchronization,
retry handling, job publication, sleep announcements and wakeups are unchanged.
Tests exercise broadcasts, nested local jobs and external injection in normal
and short search modes at narrow and wide pool sizes.

Victim traversal uses three contiguous slices in the original randomized
cyclic order, excluding the worker's own queue without a per-victim filter.
Steal retry semantics are preserved. An exhaustive test compares every owner
and starting position against the cyclic specification at widths through96.

## Candidate 27 refinements

CPU-wide instruction profiles identified validation hashing as the Wasm
function-table regression. Wasm now selects wasmparser's existing randomized
hashbrown backend by disabling its std feature and the encoder's forwarding
feature. Validation remains enabled. This uses the dependency's noncryptographic
hasher; it does not claim SipHash-equivalent adversarial collision resistance.
The shared dense index was not implicated and stays unchanged.

Automatic Wasm pools again activate compact arenas using the configured thread
budget, while reserving only the selected worker count. The earlier change had
inadvertently disabled compact arenas when automatic scheduling selected a
narrow pool. Explicit widths keep their existing behavior.

DSO archive extraction reuses LazyTable's Bloom filter with the existing cheap
routing hash before computing keyed name confirmation. Keyed hashes still
control table placement and identity. A routing-collision test verifies that
the negative filter cannot substitute for identity checks.

RISC-V section classification and GP target collection share one scan. An early
CALL or alignment exit still scans the remaining suffix for absolute or TLS
relocations. Relaxation planning stays serial for at most four input files,
where a single substantial object cannot feed the pool usefully.

All ELF pools use the existing empty-queue checks.
Requested widths and search windows are unchanged. Caller-owned wide pool
startup uses bounded CPU spin backoff while waiting for construction to finish;
it never yields or sleeps. This differs from the rejected idle-search backoff.

Candidate 27 passed targeted unit tests, ELF resolution, RISC-V, cross-ELF,
Wasm execution/GC, malformed-input and publication checks. All six fixed
diagnostic groups passed instruction and output guards. Formal qualification
is still pending; these diagnostics do not establish final wins.

## Candidate 28 scheduler follow-up

Candidate 27 failed the native gate: three 32-thread instruction flags and
confirmed w1 wall-time losses at 48 and 96 threads. CPU-cycle profiles showed
less empty-search work but more scheduling/wakeup cost. Candidate 28 retains
bounded spin backoff before the existing yield on wide empty-queue searches.
It resets after work is executed; narrow and short search loops are unchanged.
All ELF pool constructors use empty checks, eliminating the now-unused
architecture argument from the shared primed-pool constructor.

Fixed exploratory screens recovered w1 but gave mixed Wasm timings. Fresh PGO
and full qualification remain necessary. Active-worker-only backoff and replacing
yield with spin were rejected. The latter increased native instruction counts
substantially. Every diagnostic and failed qualification remains in the record.

## Rejected experiments

- Broad short idle windows regressed substantial RISC-V workloads by 14–37%.
- Crossbeam backoff in the narrow idle search increased instruction counts;
  it was removed after the fixed diagnostic screen.
- Timed startup waits did not improve the remaining GP workloads.
- Grouped thread joins added about 1.7 ms to the 96-thread 4K GP-pair workload.
- Ordinary asynchronous pool shutdown also regressed GP cases by 0.7–1.0 ms.
  Both retirement approaches and their ownership plumbing were removed.

The first shutdown experiments affected only the initial pool. The GP workload
uses a deferred pool, so those early measurements did not test the intended
shutdown path. Later experiments corrected ownership before measuring it.

## Evidence rules

Each changed candidate receives a fresh private PGO build using the held-out
training recipe. The source-qualified retention step keeps prior counters for
unchanged normalized symbols with matching control-flow hashes, even when
the fresh run also hit them. Changed or ambiguous functions use fresh
counters. The global profile is untouched. Diagnostic screens use fixed
sample counts and do not establish formal wins. Full qualification requires
both predefined primary and confirmation passes, unchanged binaries and
inputs, valid hardware counters, runtime checks, and the existing instruction
and output guards. Unsupported competitors are unavailable, never wins.
All failed and inconclusive observations are retained. No unchanged binary is
resampled merely to obtain a favorable classification.

## Candidate 29 shared traversal

Candidate 28 passed every backend diagnostic and native instruction guard,
but w10 at 32 threads had a confirmed 1.4–1.9% native wall-time regression.
Candidate 29 restores the original remote stealing behavior for native pools
through 32 workers. Both steal policies now reuse one const-generic traversal
over the existing rotated slices. The ordinary policy still attempts every
victim, preserving its epoch-pinned steal behavior; only the empty-check policy
reads the empty snapshot first. Random order, exclusion and retry rules remain
identical. The wide backoff from candidate 28 stays in place. The shared primed
pool's narrow-policy argument is meaningful again and is restored consistently.
Fresh PGO, unit and Rayon tests completed; qualification is in progress.

Candidate30 under qualification adds a std OnceLock startup gate, keeping the existing RAII release and requested worker width while parking early workers until pool construction finishes. Wasm eager two-small-direct-input parsing now reuses the existing shared short_direct_search policy. RISC-V local output records initially reserve up to64 entries to avoid reallocating and rescanning temporary labels on ordinary C objects; the same overflow count/growth remains. RISC-V high-part indexing reuses SectionRemapper::remap_deleted, factoring the existing deletion check from full relocation mapping to avoid traversing base-register changes twice. Interleaved deletion-only/full queries and backtracks match stateless lookups in tests.
General-reader reuse and a bulk-bounds discarded-field decoder were both measured and reverted: each increased Rust collections instructions, despite passing correctness tests. Those results remain archived. Candidate30 exploratory screens are not formal wins; source-qualified PGO and all gates remain required.
