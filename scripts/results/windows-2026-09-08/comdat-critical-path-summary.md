# Windows COMDAT critical-path follow-up

Retained: ANY/ANY COMDAT pairs keep their first definition before loading section
metadata. Large winner tables mark disjoint input-section slots across the existing
name shards, using the shared parallel-write helper. Mixed ANY/LARGEST and all other
selection policies retain their checks; single-worker links and tables below 16,384
winners retain scalar marking.

## Direct comparison with the published baseline

The same immutable candidate was compared twice against the adaptive-worker revision.
Only those two six-application batches are pooled here; the earlier prototypes and
the incremental marking screen are excluded.

| Application | Before mean (ms) | After mean (ms) | Improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| godot | 1029.100 | 1024.263 | +0.470% | 6/8 |
| blender | 2054.259 | 2032.031 | +1.082% | 5/8 |
| sqlite | 32.315 | 32.417 | -0.315% | 5/8 |
| ripgrep | 96.349 | 96.021 | +0.341% | 4/8 |
| clang | 1179.879 | 1179.659 | +0.019% | 4/8 |
| lld | 712.110 | 709.954 | +0.303% | 5/8 |

Godot's mean improved by 0.40% and 0.54% in the two batches; Blender's by 1.14% and
1.02%. These are modest observed gains, with substantial pair-to-pair variation.
Approximate 95% paired-t intervals, assuming independent pairs, for mean
after-minus-before time are
**[-12.342, +2.669] ms for Godot** and **[-46.891, +2.435] ms for Blender**.
Both include zero, so these samples are not statistically decisive evidence of a
speedup. No worst-case improvement or universal hardware benefit is claimed.

The other applications are approximately flat. SQLite's pooled mean is 0.102 ms
slower, while its candidate wins five of eight pairs; this does not establish a
steady regression. No samples were removed, including the slower Blender baseline
runs and the 34.772 ms SQLite candidate. Retention favors the lower target-application
means in both direct batches, subject to the uncertainty above.

## Profile and rejected debug-identity overlap

A temporary probe measured PDB type completion at 151 ms and section completion at
332–335 ms on Godot. Blender's corresponding times were 611–641 ms and 815–836 ms.
Section preparation was the limiting branch. Final synthetic-section planning,
including the input hash for the debug identity, took about 35 ms and 76 ms.
The extra probe logging was removed before performance comparisons.

Computing that identity alongside section planning passed native and Linux PE tests,
but did not establish a Godot improvement and slowed ripgrep in all four measured
pairs. That implementation and its temporary test were removed.

| Application | Before (ms) | Hash-overlap candidate (ms) | Improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| Godot | 1023.174 | 1024.029 | -0.08% | 3/4 |
| Blender | 2031.384 | 2017.709 | +0.67% | 3/4 |
| SQLite | 32.836 | 32.838 | -0.01% | 2/4 |
| ripgrep | 98.435 | 101.937 | -3.56% | 0/4 |
| Clang | 1184.754 | 1174.154 | +0.89% | 3/4 |
| LLD | 718.711 | 716.828 | +0.26% | 2/4 |

## Intermediate COMDAT screens

The shortcut-only screen observed +1.51% on Godot (4/4 wins), +0.02% on Blender
(2/4), -0.78% on SQLite (2/4), -0.98% on ripgrep (1/4), +0.17% on Clang (2/4), and
-0.38% on LLD (2/4). Its four-pair uncertainty intervals span zero. It is not pooled
with the final candidate.

Adding parallel marking was first measured against the shortcut-only binary.
Godot changed from 1026.614 to 1029.117 ms (-0.24%, 2/4 wins), and Blender from
2028.267 to 2017.377 ms (+0.54%, 3/4 wins). These preliminary incremental results are
also excluded from the direct comparison table.

## Method and validation

Each application/batch received one warmup pair and four measured pairs in
AB, BA, BA, AB order. The confirmation reversed application order. Link timings
include process startup and termination, with statistics disabled, full PDBs,
fresh outputs and as-is OS caches. Input/tool/source audits, quiet-host checks,
runtime/debugger validation and audited reclamation occur outside link timing.
These are Bald-versus-Bald comparisons, not new competitive RAD scores.

Across the five optimization comparisons, all 260 suite links passed fresh native
runtime and debugger checks and were independently rehashed before reclamation.
All 104 measured PDB pairs matched byte-for-byte. The final direct comparisons
account for 120 of those links and 48 matching PDB pairs. Profiles and build-smoke
links are excluded from these counts.

The retained source passed 21 focused unit tests on Linux and Windows, 59 reported
Linux PE integration cases and 60 reported native PE integration cases. Some cases
are platform/tool gated. Existing coverage checks large cyclic graphs, serial versus
parallel images, COMDAT policy constraints, later LARGEST promotion, GNU keys,
GC/ICF, ARM64 and debug outputs. Formatting and Clippy with warnings denied passed.
All 670 native source files match the measured inventory exactly, and local source
matches after CRLF normalization.

The first Chromium check stopped at its existing free-space preflight before linking.
Only generated Cargo development artifacts were reclaimed; release tools, release
build cache, source and raw benchmark evidence were preserved.

The candidate-first Chromium retry passed fresh runtime and live-debugger checks.
DLL, PDB and import-library bytes were identical to baseline. All six outputs
(17,124,850,620 bytes) were independently rehashed and reclaimed. The large-image
serialized output path remained selected. This single correctness pair is not used
for a Chromium performance claim.

Only code and this compact note are published. Raw JSON, logs, temporary probe
patches, source inventories, captures and immutable measured tools remain private.
