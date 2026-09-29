# Remaining article losses and corpus coverage

Measured September 20, 2026 after shipping `f453f1d4`. The qualified worker-policy/PGO changes were committed and pushed before this investigation. No additional linker optimization is claimed here.

## Matched comparisons

Current shipping Bald PGO versus the **same frozen Rust Mold binary** used by the earlier ext4 corpus qualification (SHA-256 `64581c73b3ac4c7417f431f6258f7f6bbac44f9e137468b43fa2bd17c51b97c6`, source `0e9fa3df085572d61ba452a64118838856c201ba`). `matched.json` and `ablations.json` retain binary hashes, exact commands, samples, output hashes/sizes, arm orders and paired intervals. Warm inputs, ext4 outputs, cache disabled, automatic workers, one warmup per arm followed by 12 balanced pairs. Profiling is separate from timing. This is a diagnostic extension of the earlier qualification, not a fresh full-corpus qualification. ELF structure and same-arm reuse hashes are checked; application execution is not repeated here.

| Workload | Output / process mode | Bald median ms | Mold median ms | Paired Bald/Mold [95% interval] |
|---|---|---:|---:|---:|
| Godot debug | fresh, fork | 900.82 | 796.16 | 1.134 [1.100, 1.160] |
| Blender release | fresh, fork | 351.42 | 320.85 | 1.109 [1.040, 1.203] |
| Clang release | fresh, fork | 174.19 | 229.45 | 0.794 [0.703, 0.870] |
| Clang release | reuse, fork | 200.81 | 150.17 | 1.359 [1.293, 1.386] |
| Godot debug | fresh, no fork | 1115.48 | 833.37 | 1.358 [1.291, 1.494] |
| Blender release | fresh, no fork | 438.96 | 316.13 | 1.384 [1.333, 1.413] |
| Blender debug | fresh, no fork | 1814.26 | 1807.12 | 0.990 [0.980, 1.044] |
| Clang release | fresh, no fork | 213.15 | 233.64 | 0.894 [0.800, 0.962] |
| Clang release | reuse, no fork | 234.21 | 149.76 | 1.564 [1.473, 1.590] |

Intervals use paired log ratios, so the point estimate need not equal the ratio of the two medians. Above one favors Mold. Caller wall is measured; descendants drain before the next arm. Fork-on matches the previous corpus contract. It narrows Godot/Blender losses substantially but does not eliminate them. No-fork exposes additional process teardown costs; the difference is not all useful output-generation work.

## Where the time goes

Three separate instrumented runs per cell produce `phase-summary.json`; original phase logs are retained. Phase boundaries differ across linkers. In particular Bald's `resolve` also overlaps prelayout classification and merge-section scanning/deduplication (`bald-elf-finish-resolution/src/resolution.rs`). It is incorrect to compare that timer directly with Mold's symbol-resolution timer.

* **Godot:** Bald spends roughly 397 ms before writing versus Mold's 225 ms (read plus before-copy). Bald extraction is 93 ms, combined resolution/prelayout 218 ms, and layout 65 ms. Bald's write phase is actually faster, 511 versus 574 ms. Sampled user-space hotspots include merge-string scanning and long-fragment deduplication, as well as relocations. This directs investigation toward the prewrite pipeline rather than output size or simply a slower writer.
* **Blender release:** approximately 219 versus 138 ms before writing; Bald extraction takes 64 ms and layout 81 ms. Writing is again slightly faster, 154 versus 168 ms. Output is smaller too: 260 MB for Bald versus 271 MB for Mold. Godot's Bald output is also smaller (1.087 versus 1.197 GB).
* **Clang reuse:** retaining the previous output file changes the memory/I/O path even though both tools perform full links with Bald's cache disabled. Mold's copy phase drops from 148 to 64 ms; Bald's write phase rises from 54 to 72 ms and layout from 44 to 57 ms. Fresh Bald outputs use early mapping/prepopulation and streaming writes; the existing-output path has different prepopulation and zero-gap handling. Mold gains substantially from already allocated, cached output pages, while Bald does not realize the same benefit. This localizes the gap; it does not prove which individual memory operation should be changed. Earlier qualified experiments with full clearing, blocking/early prefaulting and disabling background reuse prefaulting did not produce an acceptable fix.

PMU data and sampled profiles are diagnostic, not timing verdicts. Bald uses fewer aggregate CPU seconds than Mold in these cases (Godot 13.3 versus 23.1; Blender release 6.5 versus 7.1; reused Clang 1.45 versus 3.89). Therefore “Bald performs more total work” is not a sufficient explanation: critical-path length and parallel scheduling matter. Mold defaults to up to 32 workers; Bald uses 16 on Godot and 12 on Clang. Matched 16-worker tests still lose (Godot 1.253, Blender release 1.439), so worker count alone is not the answer.

There is substantial ext4 page-cache locking in both linkers. The Blender Bald caller profile attributes 54.52% of sampled cycles to kernel spin locks beneath `LayoutPrepopulate::start_impl`, including page-cache insertion and dirty-page accounting. This is a concrete optimization lead for prepopulation concurrency, not proof that those CPU cycles determine wall time: Mold has an even larger aggregate spin-lock fraction and still finishes sooner. A controlled concurrency ablation is needed before changing that policy. Raw perf.data remains under `/tmp/bald-gap-diagnosis`; readable reports and the relevant caller stack are archived here.

Two output-contract-changing Godot diagnostics help rule out simplistic explanations: stripping debug still loses (1.356), and disabling dynamic exports still loses (1.389). Stripping debug reduces the absolute median gap from about 282 to 134 ms, but neither debug data nor exports alone explains it. These are diagnostics, not candidate speedups with equivalent output.

## Why the old corpus missed this

The earlier claim was scoped to a fixed corpus and contract: 133 comparable non-LTO wins, no losses, two exclusions; full LTO also had inconclusive cases. Saying “winning everywhere” without that scope was too broad.

* 102/144 captured links are identifiable as Rust by `.rlib`/`.rcgu` inputs; all 102 use section GC. The corpus contains large Rust outputs, so it is not simply missing large links.
* The 33 non-Rust non-LTO outputs have median size 5.68 MiB, 90th percentile 29.50 MiB and maximum 176.95 MiB. The new cases exercise much larger C++ links with different archive, merge-string and debug-section behavior.
* All four article inputs request dynamic exports and none enables section GC. Only 14/144 older rows request dynamic exports. Project count overstated coverage of these workload combinations.
* The old corpus always used fresh outputs. Reusing an existing output inode was outside its measurement contract. The Clang reversal is a newly measured axis, not a contradiction in the original fresh-output numbers.
* The old measurements used fork-on. Matching that contract reduces but does not remove the new losses, as the first two table rows demonstrate.
* Repeated tuning on a known corpus makes it valuable for regression detection but weaker evidence of performance on unseen inputs. Confidence intervals describe repeat noise on those exact workloads, not generalization to all programs.

The article cases should remain a separate required coverage group for broad ranking claims: large C++ debug/release, GC off/export dynamic, fresh/reused ext4 output, and explicit fork mode. Report per-case losses alongside aggregates. Do not fold these measured inputs into PGO training and continue calling them held out; acquire new held-out inputs when training expands.

## Correctness exclusions corrected

`exclusion-reaudit.json` replays GNU, Bald and the frozen Rust Mold/Wild comparators on historical Nmap and Valkey inputs using numeric ELF export parsing. **Mold has no missing application exports on any of those three rows.** Nmap's alleged omissions were GNU-unique symbols; Valkey's `string2ll` is an IFUNC. With OSABI 0, readelf prints its type as `<OS specific>: 10`, shifting whitespace-separated columns exactly as GNU-unique bindings did. This was an audit bug, not evidence of an unimportant Mold correctness defect. The parser already handles both; the regression fixture now covers IFUNC explicitly across both widths, byte orders and OSABI values.

Wild's Nmap omissions also disappear. Wild still omits 16 Valkey non-LTO application exports and fails the full-LTO link. Missing exported API symbols are a real contract difference; no application failure was demonstrated by this audit alone. Earlier article-specific findings (four missing Wild Clang vtables and extra Bald Blender exports) remain separate.

The old raw Nmap and Valkey non-LTO timings already favor Bald, so removing these false exclusions does not explain the article losses. Historical aggregate tables are preserved rather than silently recomputed under a different audit; the old report now carries a correction.

## Reproduction

Run the scripts with `uv run --python 3.13 python`. The article inputs must exist at `/dev/shm/bald-article-inputs/bench`, frozen binaries at the paths in `measure.py`, and the captured-corpus artifacts at their recorded paths. `measure.py` regenerates `matched.json`; supplemental cells are:

```python
import measure
measure.main([
    ('godot-debug', False, True, []),
    ('blender-release', False, True, []),
    ('godot-debug', False, False, ['--no-export-dynamic']),
    ('godot-debug', False, False, ['--strip-debug', '--no-export-dynamic']),
], name='ablations')
```

Run `profile.py` separately, with no competing benchmark or build. `reaudit.py` regenerates the exclusion audit. The earlier article-improvement report retains full correctness qualification and source/profile provenance for the measured shipping Bald. The corpus summary comes from `ext4-qualification-2026-09-20/mold-primary.json.gz`, classifying language by linker arguments rather than the compiler-driver label (GCC also drives many Rust links).
