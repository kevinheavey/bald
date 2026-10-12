# Startup-seeded ARM arena experiment

Status: discovery; no production change adopted.

The rejected threshold experiments changed the shared allocator's cold path even for ineligible Clang links. This alternative reserves worker arenas only at eligible link startup and leaves `AlignArena` unchanged. The hypothesis is that a single eligible startup decision can recover page-fault savings without the repeated inactive allocator check.

Prototype: Linux AArch64, one-shot ELF, full command-input estimate in [1, 2) GiB, 512–16,383 inputs, actual initial pool 16 or 32 workers. Each worker receives an 8-MiB first block from a 2-MiB-aligned anonymous mapping. Existing memory-advice arena budget grants or declines huge-page advice. Ordinary growth and all other routes retain the old allocator. The allocation remains demand-paged, with at most 256 MiB reserved for 32 workers.

Control is the previous immutable 6ddb12cc6582335766f7e91fbc58d9231aa87e16 build. Discovery uses fixed 24 balanced pairs in all four fresh/reuse, fork/no-fork modes for LibreOffice release and Clang release (8 cells). Output digests must match. This screening is not qualification. A promising screen requires independent wider regression qualification, an independent primary LibreOffice confirmation, and a fixed 256-pair Clang reuse/fork safety check with one-sided 99% lower control/candidate bound above 0.99 before adoption. No extension of that final safety sample to obtain a pass.

No GitHub CI is run. Private source and binaries are retained on the rented ARM machine; other machines and the working repository's production files are unchanged during discovery.

The fixed discovery screen completed all 384 timed samples with matching initial output digests in every cell. Individual candidate/control ratios (95% intervals; these are discovery, without family-wise claims):

| Case | Candidate/control [95% interval] |
|---|---:|
| libmergedlo.so-release.fresh.no-fork | 0.969593 [0.958258, 0.981062] |
| libmergedlo.so-release.fresh.fork | 0.959135 [0.946397, 0.972045] |
| libmergedlo.so-release.reuse.no-fork | 0.914846 [0.905308, 0.924485] |
| libmergedlo.so-release.reuse.fork | 0.920056 [0.906231, 0.934092] |
| clang-release.fresh.no-fork | 0.982791 [0.960413, 1.005691] |
| clang-release.fresh.fork | 1.004402 [0.997241, 1.011614] |
| clang-release.reuse.no-fork | 1.000427 [0.994476, 1.006414] |
| clang-release.reuse.fork | 0.996007 [0.987480, 1.004607] |

The screen supports further qualification. Native correctness checks and a forced rebuild precede the predeclared independent 256-pair Clang reuse/fork safety check. It is run before the wider matrix to reject cheaply if the inactive-path regression remains. No production adoption is inferred from this screen.

Native ARM storage/memory-advice tests pass (14 tests), including a new check of aligned disjoint zero-filled worker slots and repeated installation preserving live allocations. Native affected Clippy passes; old-base size/wildcard guards pass (615 crates). Local Apple ARM affected tests and Clippy pass. Adding the test changes only build-ID and non-loaded debug bytes in a forced ARM rebuild; all loaded runtime code/data/layout match the discovery candidate.

The tested final packaging restricts the two new dependencies to Linux AArch64; `tested-source.patch` adds the ownership test and that target-specific manifest. It must pass an additional ARM loaded-runtime equivalence check before the independent matrix. The discovery executable remains immutable.

EPYC and Ryzen rebuilds against the same archived control have identical loaded machine code, addresses and sizes. The only changed read-only data are six panic source line numbers (`174 -> 213`, `318 -> 357`) for `bald-input-storage`, verified from their source-location records. Build-ID notes also differ. Both hosts produce the same binary hash pair, so the metadata-only analysis applies to both. Their private checkouts and default binaries have been restored; immutable artifacts remain. No x86 runtime performance claim is based on timing noise.

The fixed independent 256-pair Clang reuse/fork check passes its predeclared safety gate. Control/candidate is 0.995103, 95% interval [0.991779, 0.998438], one-sided 99% lower 0.991153 > 0.99. Candidate time is about 0.49% greater: this excludes a >1% slowdown but does not establish exact parity or zero cost. All 512 samples and output digests are retained. No extension or pooling with discovery is used.

The target-specific manifest rebuild has identical loaded ARM runtime code/data/layout to the measured binary, with only build-ID changes (`targeted-loaded.json`). The wider qualification therefore uses that immutable candidate after correctness checks, against the same pinned control. It is the previous six-workload, four-mode, 24-round matrix plus an independent 64-pair LibreOffice fresh/fork confirmation. Conservative joint reporting includes 48 matrix comparisons, primary confirmation, and the safety run's regular win/loss comparison (50 comparisons). This stricter combined reporting layer was specified while the matrix was in progress; fixed samples and the noninferiority gate were specified before their respective runs. The separately predeclared noninferiority gate remains mandatory. No interim stops. Focused results will not replace the full 84-case geomean.

Local runtime/pool tests also pass (12 pool tests); their log is retained. Workflow definitions remain manual-only and none was dispatched.

Fixed qualification and confirmation completed: 24 matrix cases / 1,728 timed samples, 128 primary samples and 512 safety samples. Joint reporting has 30 wins, zero established losses, 20 not established (50 comparisons): 24 Mold wins and five matrix incumbent wins, plus the primary win. Structural validation has 72 records, 18 poisoned-reuse passes and no A/A false win/loss; applications were not executed.

Primary LibreOffice fresh/fork control/candidate is 1.055453 [1.044832, 1.066182], about 5.25% less time. The original design satisfies its 1% safety gate but retains the measured 0.49% Clang cost. It is held as a private prototype while the outlined design tests a tighter win-win requirement; `eligible_to_ship` in the summary refers to the original statistical gate, not production adoption. The full 84-case geomean is unchanged.

Matrix LibreOffice incremental results:

| Case | Control/candidate [95% interval] | Less time |
|---|---:|---:|
| libmergedlo.so-release.ext4.fresh.no-fork | 1.039370 [1.022953, 1.056050] | 3.79% |
| libmergedlo.so-release.ext4.fresh.fork | 1.034680 [1.027097, 1.042320] | 3.35% |
| libmergedlo.so-release.ext4.reuse.no-fork | 1.105274 [1.092381, 1.118318] | 9.52% |
| libmergedlo.so-release.ext4.reuse.fork | 1.091073 [1.073390, 1.109046] | 8.35% |
