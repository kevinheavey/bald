# Windows full-suite verification — 92bbb94d

Candidate `92bbb94dd0c6eb6818d083f8b307c15b0703977f`, using the same Rust implementation as the earlier `87b9e1df` Blender/Clang/LLD comparison. The intervening commits change reports and benchmark retention. The later ICF and buffer-cache candidates are [separate experiments](windows-optimization-followup.md), were not promoted, and are not measured by this report.

## Confirmed results

All four rescored workloads lead ordinary RAD on both median and arithmetic mean, and every measured Bald link wins its corresponding ordinary-RAD pair. The paired 95% intervals all favor Bald. Seconds are complete linker-process wall time.

| Application | Bald median | RAD median | Median time saved | Bald mean | RAD mean | 95% paired RAD/Bald ratio |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Sqlite | 0.036879 | 0.059734 | 38.26% | 0.036862 | 0.060554 | [1.6095, 1.6576] |
| Ripgrep | 0.104024 | 0.130601 | 20.35% | 0.103971 | 0.130958 | [1.2324, 1.2798] |
| Godot | 1.176537 | 1.332457 | 11.70% | 1.184411 | 1.332935 | [1.1199, 1.1640] |
| Chromium | 18.711922 | 30.018030 | 37.66% | 18.685026 | 30.019187 | [1.5267, 1.6957] |

Chromium also wins against RAD's faster large-page configuration: Bald's median is 18.711922 s versus 29.512693 s, a 36.60% time reduction. Its paired RAD-large-pages/Bald ratio is 1.5762, with a 95% interval of [1.4997, 1.7293]. All six measured pairs favor Bald against both RAD settings. Bald's Chromium range is 17.035100–19.982573 s.

The [application metadata](windows-full-suite-92bbb94d-applications-summary.json) includes all four arms (Bald, RAD, RAD with large pages, and LLD), every raw sample, means/ranges/standard deviations, native validation results and post-run artifact hashes. The [Chromium report](chromium-92bbb94d-comparison.json) includes all three arms and every output's archive mapping. No slow measured samples were removed.

Together with the [same-implementation Blender, Clang and LLD results](windows-consistency-87b9e1df.md), Bald has median and mean wins over RAD on all seven available public workloads. Those earlier three measurements remain separate runs with their own storage/cache state and artifact identities. Blender and Clang still have occasional slower individual links; this report does not erase those observations.

## Method and limitations

SQLite, ripgrep and Godot each used eight position/predecessor-balanced measured rounds plus one warmup per arm. Chromium used six cyclic/reverse balanced rounds plus one warmup per arm. Both experiments built a fresh candidate from clean commit 92bbb94d; allocator and worker overrides were unset. Every arm within a workload wrote to D:. Inputs and tools remained pinned. Linking includes process startup and output writes; building, hashing, archiving and native runtime/debugger validation are untimed. No extra profiling, compression or native development work overlapped measured links.

All 108 application outputs passed native execution and source/typed-value/stack debugger checks. The independent audit matched all 216 artifacts, totaling 30,674,856,448 bytes. All 21 Chromium outputs passed the native runtime and debugger probes. Their 63 artifact references are preserved as 33 independent content-addressed copies, totaling 109,110,670,014 bytes; only exact hash-identical content within an arm shares a copy. All distinct archive files were rehashed during final certification.

The first Chromium Bald warmup took 98.684315 s. It is retained in the raw report and excluded by the same predeclared warmup rule as every other arm's warmup. Warmups ran Bald, RAD, then RAD with large pages, so they are not an order-balanced cold-cache comparison. The scored results establish warm-link performance, not a cold-start guarantee. The warmup and subsequent improvement show substantial cache sensitivity.

RAD 0.9.28-alpha omits requested CFG tables and CET metadata; Bald retains them. The RAD response removes only unsupported `/OPT:NOLLDTAILMERGE` and uses RAD's environment/timestamp equivalents. Full PDB generation remains enabled. These capability differences remain part of the comparison.

## Retention and archive recovery

Both volumes were nearly full before this pass. Historical scored PDBs were transparently NTFS-compressed in place, with each length and SHA-256 checked against its original report both before and after compression. No directory compression inheritance changed, and no historical artifact, timing or input was deleted. The two initial jobs processed 312 PDBs and increased D: free space from 25,322,778,624 to 164,273,905,664 bytes before the application suite began. Their free-space changes overlap in time and must not be added together.

- [a090674d storage audit](windows-full-suite-storage-compression-a090674d.json), [exact helper](windows-full-suite-compress-a090674d.py).
- [397e022e storage audit](windows-full-suite-storage-compression-397e022e.json), [exact helper](windows-full-suite-compress-397e022e.py).

All Chromium links and native checks completed before the final RAD PDB archive copy hit the 20 GiB reserve. Its validated working files remained intact. After measurement ended, another 72 historical PDBs were compressed and rehashed, recovering 37,343,240,192 bytes: [87b9e1df storage audit](windows-full-suite-storage-compression-87b9e1df.json), [exact helper](windows-full-suite-compress-87b9e1df.py).

The [original interrupted report](chromium-92bbb94d-before-recovery.json) is preserved. The tested `--finish-report` command verified the complete original sample order, every native validation record, input/tool identities, and the original report hash; it then copied the missing artifact and audited the complete archive. No link or native probe was rerun, and no timing changed. Recovery provenance and the harness hash are embedded in the final report. Its final completion timestamp includes this untimed recovery.

The harness now budgets for every future artifact to differ before starting measured rounds. Recovery is allowed only after all scheduled measurements and native checks already finished; incomplete rounds, changed inputs/tools and overwritten unarchived outputs are rejected. The new recovery/retention tests passed on both Linux and Windows (19 tests). The iteration harness's nine tests and the application harness's 18 tests also passed locally.

Native run directories:

- `D:\bald-workloads\comparisons\full-suite-92bbb94d`
- `C:\Users\Administrator\bald-results\chromium-link\comparison-20260906-225743`
- Chromium archive: `D:\bald-workloads\comparisons\chromium-archives\comparison-20260906-225743`

Every scored artifact remains on Windows. Only source, scripts, logs and JSON metadata were transferred.
