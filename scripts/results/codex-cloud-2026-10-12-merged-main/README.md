# Merged-main cloud revalidation — 2026-10-12

Measured main: `b3fc01a23d08addfdb1ce29ef2762ec48c494f5b`. Prior measured Bald build: `9c3014b2d7bee46d91ba77b5b136e4d385e11cc8`. This is an integrated main comparison; it does not isolate the CPU-cache patch from the other merged changes. No linker source was changed during this campaign. Main advanced during measurement; this evidence-only commit is integrated onto `dc0ed4f143370fd99da0a80040072178b3b10962`, whose later changes are **not covered by these measurements**.

## Results

- The dedicated preparation-aware nine-object test retains a qualified Bald win over Wild: **15.3% less elapsed time** at the point estimate. Six simultaneous preparation-cluster intervals and the independently copied same-code control leave a conservative **9.3%** lower saving bound. Mold: **32.6% less elapsed time**, also qualified.
- Across 14 original workloads at one/four threads, Bald's point estimates beat Wild in all 28 cells. **23 Wild wins and 25 Mold wins qualify** after 112 simultaneous contrasts and per-cell control-uncertainty correction. There are no qualified losses in these comparisons.
- Current-versus-prior Bald has **zero qualified gains and zero qualified regressions** in the independent-copy corpus comparisons. This does **not** establish parity for every case.
- The longer ripgrep release / one-thread crossover remains inconclusive: prior/current ratio `1.007747`, nominal 95% CI `[1.000195, 1.015357]`. The point estimate is 0.77% less time; neither a 1% win nor +/-1% parity is established.
- A nominal tiny relative-path / four-thread loss in the source-only corpus was checked separately using 20 independent preparations. Prior/current point ratio `0.953091`; simultaneous CI `[0.888520, 1.022353]`. Neither regression nor parity qualifies after its control bound. Preserve this unresolved case; do not call it cleared.

## Calibration and scope

The planned identical-code crossover gate **failed narrowly**: ratio 0.998315, 95% CI [0.989664, 1.007041]; the whole interval needed to fit [0.99, 1.01]. The failed gate and initial campaign exit are retained. There was no calibration retry. The remaining originally planned crossover runs continued as diagnostics, without source-only gain/parity qualification. Their nominal two gains and one loss are not retained optimization claims.

Reference claims use independent ordinary executable copies, not the failed crossover calibration. The dedicated tiny control bias bound is 1.051395. The corpus uses each cell's simultaneous same-code interval; e.g. the closest archive cell's bound is 1.160025. The qualification lower bound divides the simultaneous competitor/current lower ratio by that control bound and must exceed 1.01; a qualified loss requires the corrected upper ratio below 0.99. No favorable copy was selected.

Fixed counts were recorded before timing in `plan.json`. Preflight changed the corpus reference run to one complete ten-order forward/reverse cycle before any measurements, for exact position/pairwise balance. The relative-path follow-up was planned after the nominal diagnostic loss, before its independent-copy measurements. Counts were not extended after observing its result. No trimming, adaptive stopping or pooling of preparations/protocols.

**110,152 measured links were verified**, plus 256 separate diagnostic profile links. All recorded compiler/quiet-host checks passed and every guarded cgroup `nr_throttled` delta was zero. All 4,003 previously recorded input files still matched their hashes. Every frozen executable hash was checked again after the campaign. Primary remains static PIE; its dynamic companion has an ELF interpreter.

Warm inputs; fresh process and output; `BALD_CACHE=0`; explicit `--no-fork`; outputs on workspace overlayfs. All timed executable copies are exact bytes on common tmpfs, retaining their names. Tiny crossover affinity is one CPU; the reference and larger-link affinity is two CPUs, even for four-worker links. The ready/go clock includes exec/startup through parent exit; process-group drain and verification are outside timing. These are grouped runs on this cloud host, not a canonical full scorecard, cross-host claim, default-thread test, idle-cadence test or cache-enabled result. Different campaigns are not pooled; the dedicated tiny result is the tiny headline.

## Closest case and next experiment

The smallest Wild/current point ratio among the original 28 cells is **archive-100-percent, one thread**: 1.129401, or **11.5% less time**. Its per-cell interval favors Bald, but its simultaneous/control-corrected lower bound is 0.911584, so the lead remains **unqualified**. Selecting it for profiling is diagnostic, not a confidence claim about the minimum lead.

Two separate `cpu-clock:u` / 997 Hz / DWARF-4096 profiles used 128 verified fresh links per arm. Bald has 424 samples; Wild 410; both report zero lost samples. Bald's largest individual linker-owned flat hotspot is `bald_input_parse::object_parse_impl`: 41 samples / 9.67%. `pack_file` and the classification iterator helper each have 13 / 3.07%. Static PIE relocation has 32 / 7.55%, and three libc Intel cache-query functions total 9.20%; their callers are libc startup, not renewed Rust feature detection. These are sampled user-CPU shares, **not predicted elapsed savings**. Some Wild addresses remain unresolved, so do not infer complete comparative phase costs.

The next candidate is a genuinely serial parse/classification/collection route when the actual pool has one worker, plus reducing redundant per-member metadata walks. The profile puts archive-member materialization and section classification on this path; the current code still uses Rayon collection for lazy members. Keep archive-selection semantics, bounds checks, output ordering, error behavior and the multiworker implementation intact. Measure a candidate against all densities, object-only links, ripgrep, explicit thread widths and the unresolved relative-path case before retaining it. This report identifies the experiment; it does not claim an implemented gain.

## Reference corpus

Time saved is the point estimate `1 - Bald/Wild`. A qualified win includes simultaneous inference and the negative-control adjustment; `no` means insufficient evidence under those controls, not a confirmed loss.

| Workload | Threads | Wild time saved | Wild qualified | Mold qualified |
|---|---:|---:|:---:|:---:|
| archive-01-percent | 1 | 22.3% | yes | yes |
| archive-01-percent | 4 | 46.4% | yes | yes |
| archive-100-percent | 1 | 11.5% | no | yes |
| archive-100-percent | 4 | 31.2% | yes | yes |
| archive-25-percent | 1 | 21.5% | no | yes |
| archive-25-percent | 4 | 44.8% | yes | yes |
| chain-2000 | 1 | 50.3% | yes | no |
| chain-2000 | 4 | 58.3% | yes | no |
| chain-201 | 1 | 34.5% | yes | yes |
| chain-201 | 4 | 58.4% | yes | yes |
| chain-61 | 1 | 21.9% | no | yes |
| chain-61 | 4 | 34.8% | yes | yes |
| chain-9 | 1 | 18.2% | no | yes |
| chain-9 | 4 | 17.1% | no | yes |
| cpp-debug | 1 | 56.7% | yes | yes |
| cpp-debug | 4 | 59.9% | yes | yes |
| cpp-debug-gc | 1 | 54.2% | yes | yes |
| cpp-debug-gc | 4 | 57.2% | yes | yes |
| cpp-release | 1 | 32.8% | yes | no |
| cpp-release | 4 | 44.8% | yes | yes |
| custom-sections-12288 | 1 | 51.9% | yes | yes |
| custom-sections-12288 | 4 | 55.0% | yes | yes |
| ripgrep-debug | 1 | 61.7% | yes | yes |
| ripgrep-debug | 4 | 53.8% | yes | yes |
| ripgrep-release | 1 | 64.2% | yes | yes |
| ripgrep-release | 4 | 31.4% | yes | yes |
| shared-library-400 | 1 | 36.4% | yes | yes |
| shared-library-400 | 4 | 58.5% | yes | yes |


## Reproduction and evidence

`receipts.json` pins source revisions, binaries, hashes, sizes and preparation paths. The executable snapshots themselves remain in the cloud workspace, not Git. `inputs.json.gz` retains input identities; `host.json` the host controls. `audit.json` records final completeness checks, compiler version, versions and helper hashes.

`campaign.sh` shows the original fixed campaign and calibration stop; `continue.sh` shows the diagnostic continuation. Run `reference-relative.py`, its inference, and `profile.py` separately afterward. Frozen paths and roots in these archived scripts must be adapted together on another environment. `snapshot.py` requires the prior frozen build and the exact current build; do not substitute a different current head. Match `plan.json` and avoid running builds/profilers during timings. `helpers/` contains the measured shared harness implementation; `run.py` points at the prepared compact corpus and ripgrep captures.

Raw JSON is compressed losslessly when large; original perf text reports are compressed to preserve their formatter whitespace. `manifest.json` records original and archived SHA-256/byte counts; archives include every failed gate/log and all complete samples. `profile-*.data.gz` retains raw diagnostic samples and demangled caller reports are included. All source-only ratios use paired units averaging both source-to-inode assignments; reference intervals cluster by 20 preparations, not by the number of repeated links.
