# Archive-resolution trial — completed, cache not promoted

Candidate `0ef06abffec74683a8ce771a9791d63ffd39d20c` was tested natively against the verified baseline `75b41bdb` (the same Rust implementation as `cd04bcb9`). The complete paired Blender diagnostic found no convincing improvement, and the cache had zero reuse hits. The cache is removed from production. Only the independently tested `/DEFAULTLIB` eager-object loop fix is retained. No new competitive RAD score or larger-margin win is claimed.

## Implementation and correctness

The [prototype patch](archive-resolution-prototype.patch) recorded every archive lookup that missed across every alternate-name fixpoint. Existing successful lookups cannot change when archives are appended because the first definer wins. With unchanged roots, eager objects and lookup misses, it could reuse the same selected-object graph; otherwise it reconstructed the original graph. Recording only final unresolved symbols would have been incorrect: a new primary definition may replace a fallback that already resolved it.

The new regressions compare primary/fallback selection against LLD, ensure dormant library directives remain dormant, and check that a newly appended eager object reports duplicate definitions. They also exposed an existing loop: a `/DEFAULTLIB` file containing an ordinary COFF object was not remembered as loaded and could be appended indefinitely. The retained fix records a loaded default-library path for both archives and objects. Archive inputs retain their existing behavior. The primary/fallback and eager-object correctness regressions remain; the removed cache's reuse-counter assertion does not.

The candidate passed [85 Linux PE integration tests](archive-resolution-linux-pe.log), [five driver unit tests](archive-resolution-driver-tests.log), and [Clippy](archive-resolution-clippy.log). It then passed **87 native Windows PE integration tests, five driver tests and native Clippy**, followed by a fresh locked release build: [complete native log](archive-resolution-native-run.log). After removing the cache, all 19 archive/COMDAT integration tests pass [locally](archive-resolution-retained-fix-linux.log) and [natively on Windows](archive-resolution-retained-fix-native.log); final native Clippy also passes at `fd1b7fc8`.

## Native Blender diagnostic

[Raw report](archive-resolution-blender-diagnostic.json), [exact paired helper](archive-resolution-paired-diagnostic.py), [phase summary](archive-resolution-phases.json).

One warmup pair preceded four AB/BA pairs. Each member of two measured pairs followed RAD then LLD, including the previously problematic predecessor condition. Each member of the other two followed RAD with large pages. Baseline and candidate output paths were padded to equal lengths. Full PDB generation, native execution and debugger checks remained enabled for every link. Both Bald versions used phase profiling; probes, input/tool checks and output hashing were outside complete linker-process wall time. This is an optimisation diagnostic, not a scored RAD comparison.

| Blender | Median seconds | Mean seconds | Minimum | Maximum |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 2.389697 | 2.463208 | 2.187506 | 2.885932 |
| Cache candidate | 2.329500 | 2.428277 | 2.165481 | 2.888628 |

Every measured pair is retained:

| Pair | Baseline seconds | Candidate seconds |
| --- | ---: | ---: |
| 1 | 2.580822 | 2.888628 |
| 2 | 2.198571 | 2.213876 |
| 3 | 2.885932 | 2.445125 |
| 4 | 2.187506 | 2.165481 |

The candidate's median is 2.52% lower and mean 1.42% lower, but it wins only two pairs and retains the same roughly 2.89-second tail. More decisively, all ten baseline/candidate links (including warmups) still executed eight archive-resolution passes and **no candidate link reused a result**. Each newly loaded library invalidated reuse. Small aggregate timing differences do not demonstrate a benefit from this mechanism, so it is not promoted.

All 24 links, including the conditioning linkers, passed native runtime/debugger validation. All 86 primary artifacts were independently rehashed after the complete trial, totaling 28,332,896,888 bytes. Every baseline/candidate PDB has identical SHA-256 `99a6851c83bfbd878237afd0284b369033bf871461fccb750e4a84ebcfa156db` with equal-length output paths. No slow sample was omitted.

## Transport and retention

A later SSH retry succeeded. A reusable SSH connection allowed the source transfer, native checks and entire diagnostic to finish without another interruption. This establishes a workable retry strategy, not the cause or a fix for the intermittent authentication-stage resets.

Before timing, [the storage helper](archive-resolution-compress-retained.py) transparently NTFS-compressed the 36 PDBs from the completed `75b41bdb` Godot score, verifying each recorded length and SHA-256 both before and after. No scored file or timing was removed. The [completed storage audit](archive-resolution-storage-compression.json) records D: free space increasing from 51,846,889,472 to 64,304,390,144 bytes. Compression did not overlap measured links.

The completed temporary diagnostic was independently rehashed again before reclaiming only its 86 explicitly listed output files. The [reclamation helper](archive-resolution-reclaim-diagnostic.py) retains original reports, all timings, response files, phase logs, runtime support and candidate source/tool binaries. Scored artifacts remain untouched. The [completed reclamation audit](archive-resolution-reclamation.json) verifies the original report hash and every removed path. D: finished with 63,985,438,720 free bytes.

Native candidate: `C:\Users\Administrator\bald-results\archive-cache-build\release\bald.exe`.
Native diagnostic: `D:\bald-workloads\perf-validation\archive-cache-paired-blender-0ef06abf`.
The exact [native run script](archive-resolution-native-run.ps1) is retained as provenance; it deliberately rejects an already advanced checkout and must not be blindly rerun.

Only source, logs and JSON metadata were transferred. Native workload binaries, objects, SDK artifacts and PDBs stayed on Windows.
