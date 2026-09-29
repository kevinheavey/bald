# Windows performance experiments: no promoted optimization

Three candidates were screened against the Rust implementation at `4f916ecb`.
None established an improvement in complete native application link time, so
the production linker implementation is unchanged. The new regression test
checks that an archive member selected through an alias still diagnoses a
conflicting directive, including when the conflicting name is unreferenced.

## Compact symbol tables

The first trial removed stored hashes from completed name tables and combined
lookup/insertion into one probe. Local table-construction benchmarks improved
roughly 10–14%, but the native result did not justify promotion.

One warmup pair preceded four baseline/candidate pairs in alternating AB/BA
order. These Bald-only diagnostics used full PDB output, fresh functional and
live debugger checks, and independently audited reclamation. They are not new
RAD scores or tail-latency measurements.

| Application | Baseline median | Candidate median | Baseline mean | Candidate mean |
| --- | ---: | ---: | ---: | ---: |
| Blender | 2.118127 s | 2.128939 s | 2.114897 s | 2.124575 s |
| Clang | 1.251571 s | 1.252287 s | 1.250688 s | 1.254713 s |

The candidate won one of four Blender pairs and two of four Clang pairs.
Every measured baseline/candidate pair had identical PDB hashes. The apparent
component improvement did not translate into a whole-link improvement.

## Further fast screens

The second trial retained the original table layout but split uneven hashing
batches by symbol count. It improved a local single-large-object stress case,
but its two Blender links took 2.219/2.163 s and Clang took 1.257/1.301 s.

The third trial accumulated validated alias directives only from newly selected
objects within an extraction pass. Its Blender links took 2.286/2.139 s and
Clang took 1.245/1.277 s. The earlier baseline screen took 2.104/2.118 s on
Blender and 1.257/1.286 s on Clang. These screens ran in separate batches,
including a candidate build, so cache/order effects prevent precise comparisons.
Neither screen provided a convincing reason to proceed to a full comparison.

The repeated default-library extraction passes remain a candidate for further
work. Caching alias directives within one pass did not eliminate those restarts.
Any attempt to resume across new libraries must preserve lazy member order,
strong/fallback precedence, entry changes and late default-library exclusions.

## Validation and private evidence

Both name-table candidates passed 85 Linux PE integration tests and the
collision/ordering tests. The compact-table candidate also passed Clippy.
The directive-cache trial passed the COFF/driver unit tests and the affected
PE symbol, archive and GC tests. Its new late-conflict regression also passes
against the restored production implementation on Linux and native Windows.

All 36 native screen/comparison outputs passed functional and live debugger
validation. Their artifacts were independently rehashed before reclamation;
every timing, log, tool identity, source snapshot and audit is retained privately.
No scored artifact was changed. Raw reports and compiled workload artifacts are
excluded from this commit.

Reports are under `D:\bald-workloads\.bald-iteration`: `runs/20260907-110052-636710`,
`runs/20260907-110131-330504`, `pairs/20260907-110343-130834`,
`runs/20260907-110855-671964`, and `runs/20260907-111556-752591`.
The local experimental sources, harnesses and logs remain in
`/tmp/bald-name-probe`. SSH initially reset repeatedly before authentication;
retries eventually succeeded and the connection held through native testing.
