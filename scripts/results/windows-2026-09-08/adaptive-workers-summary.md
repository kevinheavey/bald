# Adapt Windows PE worker pools to selected input size

Retain the adaptive worker route. It reduces pool overhead on small links while
allowing larger selected inputs to use the full default width after expansion.
This borrows the ELF driver's two-stage execution approach and its shared pool
lifetime handling. No PGO, topology/affinity changes, or persistent cache is added.

## Repeated native comparison

Two batches of the same immutable candidate versus the same immutable baseline,
each with a warmup pair and four measured AB/BA pairs per application. All samples
are included. Timings cover the complete process with stats disabled, fresh images,
and full PDB generation. Inputs and sources were checked for changes. All 120
outputs passed fresh runtime and live debugger checks and were independently
rehashed before reclamation. All 48 measured PDB pairs matched.

| Application | Before mean | Candidate mean | Improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| sqlite | 36.346 ms | 33.084 ms | +8.977% | 8/8 |
| ripgrep | 104.880 ms | 99.059 ms | +5.550% | 8/8 |
| godot | 1041.871 ms | 1032.842 ms | +0.867% | 6/8 |
| blender | 2039.540 ms | 2041.841 ms | -0.113% | 5/8 |
| clang | 1197.351 ms | 1174.942 ms | +1.872% | 8/8 |
| lld | 720.876 ms | 708.702 ms | +1.689% | 8/8 |

SQLite, ripgrep, Godot, Clang, and LLD improved in both batches. The SQLite and
ripgrep gains are substantially larger than the sub-millisecond differences in
the previous symbol-reuse experiment. These comparisons use uninstrumented full
links and must not be pooled with that experiment's stats-enabled timings.

Blender is an unchanged-routing control: its command input count exceeds this
route's eligibility bound. Its batch means changed direction (-0.826%, +0.592%),
and its pooled candidate mean is 0.113% slower, about 2.3 ms on a two-second link.
An approximate paired t 95% interval for the mean difference is -25.8 to +30.4 ms; neither
a Blender improvement nor a steady regression is established. Other positive
results are observations on this host/corpus, not universal speedup guarantees
or newly scored comparisons against RAD.

Godot's favorable means repeat, but its approximate paired 95% interval (-18.9 to
+0.9 ms) also spans zero. Its evidence is weaker than the eight-of-eight wins for
SQLite, ripgrep, Clang, and LLD. These intervals assume independent pair differences;
they do not establish equivalence or characterize other machines.

Confirmation progress was streamed through the existing SSH session, avoiding
additional inspection processes on the benchmark host during that batch.

## Same-binary worker screen

One warmup per width followed by two forward/reverse measured blocks.
All 90 outputs passed native runtime/debugger validation and were independently
rehashed before reclamation. PDBs matched across all five widths in every block.
This screen selects experiments; two samples per cell are not a final score.

| Application | Default | 4 workers | 8 workers | 16 workers | 24 workers |
| --- | ---: | ---: | ---: | ---: | ---: |
| sqlite | 36.207 ms | 31.321 ms | 31.638 ms | 33.406 ms | 33.450 ms |
| ripgrep | 104.185 ms | 114.243 ms | 101.731 ms | 100.352 ms | 102.299 ms |
| godot | 1040.881 ms | 1328.890 ms | 1090.836 ms | 1034.494 ms | 1039.280 ms |
| blender | 2023.975 ms | 2506.463 ms | 2105.286 ms | 2025.873 ms | 2000.855 ms |
| clang | 1186.333 ms | 1537.335 ms | 1219.190 ms | 1192.437 ms | 1175.900 ms |
| lld | 718.412 ms | 926.638 ms | 751.318 ms | 720.355 ms | 710.981 ms |

Small and large programs have different preferred widths. A blanket narrow pool
would materially regress the large programs. The prototype applies only to
automatic Windows PE links with 1–128 command inputs and more than eight available
default workers. It starts with eight workers, retains eight through finishing
when selected COFF objects total at most 128 MiB, and otherwise switches to the
previous full width after archive extraction. Large command lists, explicit
thread counts, configured `RAYON_NUM_THREADS`, and non-Windows invocations retain their
previous routing. The byte decision uses selected object data already in memory.

## Correctness and scope

The worker decision has tests for command-count and byte boundaries, small-host
capacity, and large byte totals. Existing GC/ICF precedence coverage now also
compares automatic routing with explicit one/four-worker output. Explicit CLI
worker counts and any configured `RAYON_NUM_THREADS` suppress the new route.
Post-expansion pool creation failures retain the environment-error category.

The candidate passed 15 focused unit tests and 59 reported PE integration cases
on Linux, and 15 unit tests, 60 reported PE integration cases, and Clippy on Windows. Formatting and Linux Clippy
with warnings denied passed. Some integration cases are platform/tool gated.
Native source inventory matched the measured build and all 670 local source files
with CRLF normalization for the cross-machine comparison.

Raw reports, executable snapshots, source inventories, and logs remain private.
Only the implementation, regression coverage, and this compact summary are published.

Chromium's baseline and candidate both passed fresh native runtime and live
debugger validation. DLL, PDB, and import-library bytes matched. All six artifacts
were independently rehashed and reclaimed. Its serialized large-image output
path was preserved. This was one correctness pair, not a Chromium speedup score.
The first attempt stopped at the free-space preflight before linking; rebuildable
debug caches were then cleared and the separate retry completed. No evidence or
immutable measured tool was removed.
