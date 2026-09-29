# Optimized archive and output pipeline checkpoint

Source `15e974cc` reduces archive-table storage, refills cached archive parse work,
reserves output capacity before CODE and overlaps private output writing with
validation when CODE itself is at least 2 MiB. The complete primary run is
**49/54 comparable Wild wins and 56/56 LLD wins**; five Wild losses remain.
This is not an across-the-board result. No new confirmation campaign was run.

Fresh optimized binary: SHA-256
`42d5b658d4bf3239f06e231cba44c917f0128bba85608496509fe3dc1f0c48db`,
`/tmp/bald-wasm-archive-output-pgo.4zd56uv3/rust-use/release/bald-wasm`.
The fixed PGO corpus retains 29,743 unchanged function records and adds 18,142
fresh records. Acceptance fixtures remain held out; no global profile is promoted.
Before is source7ffe's passing optimized binary
`dae2509a0ea2ee09d1a3e2e62acccfb3dc892f7fcc4d185f8dea1cc30a687946`.

| Remaining loss | Workers | Before ms | After ms | Wild ms |
|---|---:|---:|---:|---:|
| large-code-archive-tail | 8 | 32.304 | 31.162 | 28.748 |
| large-code-archive-tail | automatic | 32.533 | 31.008 | 30.273 |
| rust-ripgrep | 8 | 32.345 | 28.571 | 26.370 |
| rust-ripgrep | automatic | 31.915 | 28.446 | 25.020 |
| rust-pulldown-cmark | 8 | 12.318 | 11.855 | 11.669 |

Pulldown is faster than the same-run before binary, but its previous narrow Wild
win does not repeat in this batch. Archive-tail and ripgrep improve at eight and
automatic workers without closing their gaps. Only 24/56 before/after elapsed
medians improve overall: several serial rows regress despite fewer instructions.
For example above1 changes36.536→38.342ms, archive-tail1 43.220→44.602ms,
and ripgrep1 43.426→44.563ms. They remain ahead of Wild in this run.

The maximum instruction ratio is **1.0122324506439286**, within the 3% guard.
All56 before/after output hashes match. Eight elapsed/instruction samples and two
RSS samples per row pass integrity/counter checks. Validation passes:85 Wasm units,
16 archive units,185 integration tests (nine skips),46 GC32,46 GC64, and2,694
malformed-input comparisons. A separate4MiB valid/invalid-body publication check
passes at one/eight workers before benchmark timing begins, including byte/error
identity, existing-output preservation and temporary-file cleanup.

`wild-archive-output-pgo-records.tar.gz` contains the four complete primary records,
56 rows, source/binary identity, PGO metadata, correctness and publication checks,
manifests, raw samples, audits and the separate offline annotation of the earlier
saved profile. The archive is4,743,234 bytes with SHA-256
`19d592fd73d29ab6ebc9ecb977715bd5b7def2b3cd8092844b274932ee6fce92`.
Readback verifies all records and reports no guard failures. Builds, correctness,
publication checks, profiling and archive work are outside acceptance timing.

Next experiments target empty-table scans in native extraction and unnecessary
provider-name compaction when all names are unique. Both are separate ordinary
trials against a frozen ordinary build of sourcea48 before further optimized work.
