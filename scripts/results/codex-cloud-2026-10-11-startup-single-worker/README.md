# Single-worker startup without a thread handoff
Preparation qualification added October 12: these timings use one copied executable preparation per arm. Later same-code, independent-copy controls measured a 7.6% backing-file difference on this host. Treat the elapsed-time estimates as observations of those preparations, rather than isolated code-benefit estimates. See the [preparation-aware CPU-cache report](../codex-cloud-2026-10-12-gnu-cpu-cache/README.md) for controls and updated qualification.

Retained source: `b4d5c46d135f6ebc3dfc426e9e58d8e1729c89d0`.
Baseline: `acfea2e61ba6dd1714c515dc0c6c6dff1d9e5f4a`, including the retained
argument optimizations and runtime/plugin fixes. Exact executable receipts are
included. This is a startup optimization, not a new thread-count policy.

A one-shot ELF invocation with one worker and known estimated input volume at
most 256 KiB now recruits its calling thread for Rayon's worker zero. It avoids
creating a thread and transferring the link to it. Scope/join operations still
drain all work. Caller recruitment is declined if the caller is already in
Rayon. Embedded invocations retain removable registries; larger or unpriced
input sets and wider pools retain dedicated workers. The gate uses the existing
input estimate with no new probes, vendor/host names, fixture names or linker
identity checks. The estimate prices command-line inputs, not a guaranteed
bound on subsequent archive or script expansion; broader workloads still need
qualification.

The first candidate applied caller recruitment to every single-worker one-shot
ELF link. The initial 32-cell pilot found a dense-archive slowdown and a wider
shared-library slowdown. An independent wider repeat was inconclusive near
parity; dense-archive point estimates remained roughly 5–6% worse on two-CPU
affinity. A one-CPU placement diagnostic reduced the dense difference to about
1% at the point estimate. Exact placement/local-heap causes were not isolated.
The retained revision therefore limits admission to priced small input sets;
the prototype remains in history as `23d33693` and its measurements are archived.
Its performance conclusions are not substituted for the retained revision.

## Calibrated small-link results

Every arm uses equally prepared, byte-checked ordinary copies on a common tmpfs
filesystem, including pinned Wild and Mold. This prevents the executable
preparation confounder found in the argument investigation. Outputs remain on
overlayfs. Source/build flags, inputs, explicit one-worker budget, ready/go exec
boundary, disabled reuse cache, no-fork mode, fresh output, group draining and
output verification are held fixed. No timed process is reused.

On **two-CPU affinity** (headroom under the four-core cgroup quota), the retained
candidate independently confirmed these results:

| Case | Versus prior Bald, ratio (simultaneous CI) | Versus Wild | Versus Mold |
| --- | --- | --- | --- |
| chain-9 | 1.086 (1.046–1.126), win | 1.006 (0.949–1.067), inconclusive | 1.253 (1.195–1.314), win |
| chain-61 | 1.064 (1.014–1.117), win | 1.116 (1.054–1.182), win | 1.211 (1.164–1.259), win |
| chain-201 | 1.022 (0.978–1.067), inconclusive | 1.333 (1.265–1.404), win | 1.190 (1.148–1.233), win |

Ratios are rival/candidate elapsed time. The confirmed nine- and 61-object gains
versus prior Bald correspond to **7.9% and 6.0% less elapsed time**. The nine-object
case remains inconclusive against Wild. Wild ratios of 1.116 and 1.333 on 61 and
201 objects correspond to about 10.4% and 25.0% less time than Wild. The 201-object
before/after result is inconclusive; no improvement is attributed there.

The final small-link confirmation has 32 independent blocks of 32 balanced
four-arm rounds for each of three cases: **12,288 verified fresh links**.
Within-block paired log ratios are averaged, then Student-t intervals are
computed over the 32 block means. Bonferroni adjustment across nine comparisons
uses individual confidence level 1−0.05/9, giving a family confidence level of
at least 95%. The existing 1% practical margin remains unchanged.
`inference-cpu2-fresh.json` retains block means and adjusted classifications.

A same-binary A/A calibration has 128 blocks of 64 balanced pairs (16,384 links):
ratio 0.99887, nominal 95% CI [0.99427, 1.00350], inside the 1% parity gate.
An earlier two-CPU calibration was invalidated by new cgroup quota throttling;
its complete partial observations remain in `calibration.json.gz` and were not
used. A separate fresh two-CPU campaign passed every guard. No observations
were discarded, trimmed or retried within an accepted campaign.

The **one-CPU** campaign is reported separately: its A/A calibration passed
with ratio 0.99936, CI [0.99309, 1.00568]. The same 12,288-link nine-comparison
confirmation found all three before/after results inconclusive (point estimates
about 1–2% faster); the nine-object Wild comparison also remains inconclusive.
The 61- and 201-object comparisons beat Wild and Mold, and nine objects beat
Mold. Do not pool affinities or present the two-CPU gain as universal.

A planned default-setting diagnostic omitted `--threads` under one-CPU affinity,
so existing topology policy chose one worker: ratio 1.02517, nominal interval
[1.01428, 1.03617], a roughly 2.5% throughput increase. It is one additional
diagnostic, not a suite-wide default-settings or cross-host claim.

## Regression and correctness checks

The bounded 32-cell pilot (14 original cases plus two relative-path controls,
one and four threads, eight blocks of eight balanced pairs) verified all
4,096 links with no loss classifications. Its nominal wins are not used as
confirmed suite-wide gains. All four cells in an independent dense-archive /
shared-library protection repeat (16 blocks of 16 pairs, 2,048 links) are
inconclusive near parity. This detects no confirmed regression but does not
establish equivalence or rule out small regressions on unmeasured workloads.
Every accepted block passed quiet-host/no-compiler checks and had unchanged
cgroup throttling counts. Warm input pages, grouped CPU cadence and compact
corpus are explicit limits; this is not the original idle-cadence scorecard.

Validation of the retained revision:

- 28 pool/policy tests passed, including the 256-KiB admission boundary, unknown
  and larger inputs, nested existing registries, wider pools, no worker startup,
  scope/join completion and repeated embedded calls. The initial prototype also
  passed 11 ELF-driver tests; initial/final logs distinguish revisions.
- Root all-target Clippy with warnings denied, formatting, 609-crate size and
  wildcard-import checks passed.
- Ordinary locked Cargo release builds produced both executables without caller
  Rust flags/wrappers. The retained pair is from `bounded-build.log`.
- All 28 corpus before/after output pairs matched byte-for-byte (56 links).
- All 20 direct/response alias comparisons matched (40 links), including
  explicit WebAssembly, wasm-ld/bald-wasm, MinGW and mixed-case lld-link. Headers,
  answer=42 code and MinGW heap/base-file behavior were checked; execution of
  PE/WebAssembly binaries is not claimed.
- Actual GCC/LLVMgold executable LTO, LLVM full/ThinLTO PE, static PIE/dynamic
  companion, default fork/no-fork completion and missing-companion checks passed
  at one thread through the shared runtime verification script.
- Cache-enabled cold/repeated links passed with and without fork (24 links),
  with identical repeated outputs and recorded cache files. A functional-only
  subreaper adopts/reaps children: the first use of benchmark group draining
  failed on an unchanged baseline orphan zombie retained by PID 1. This checker
  correction does not modify the benchmark timer or production behavior.
- A syscall trace verifies one worker clone in the prior tiny link and zero in
  the retained tiny link; both outputs execute correctly.
- Environment validation passed 84 checks and traced 4,002 input identities.
  Readiness selects the retained release pair. No registry/environment
  publication or merge occurred.

## Reproduction and remaining startup cost

Scripts use explicit cloud paths; adapt all together. `snapshot.py` recreates
an empty snapshot tree from the durable earlier release archives, current Bald
artifacts and pinned references. Verify receipts first; historical source/paths
must not silently become newer artifacts. Baseline restoration uses the earlier
argument investigation's exact archives. The current target release pair is
kept in the workspace; temporary before/prototype/after/reference snapshots live
under `/tmp/bald-startup-cloud-20261011`. The source and hashes let the unbounded
prototype be rebuilt if temporary snapshots are gone. Git contains compressed
raw observations, receipts, scripts and logs, not large executables.

`verify.sh`, `check-startup.py` and `check-cache.py` reproduce functionality.
`bounded-pilot.sh`, `confirmation-cpu1.sh`, `confirmation-cpu2-fresh.sh` and the
matching inference scripts reproduce the recorded methods; labels must be fresh
so earlier evidence is not overwritten. The two-core failed calibration is
retained separately. This turn's checked reproducible CI cache was removed to
maintain the unchanged output-space guard; datasets and reference artifacts
were preserved.

CPU-feature/cache discovery and static PIE relocation still account for much of
tiny-link startup. The previous narrow CPU probe cannot remove general Rust
initialization while memchr's AVX2 dispatcher still uses it. Disabling SIMD or
bypassing its OS-state checks is not part of this change. The retained result
removes worker startup/handoff for a bounded set of one-worker ELF invocations.
Production-size C++ and other hosts remain unqualified.
