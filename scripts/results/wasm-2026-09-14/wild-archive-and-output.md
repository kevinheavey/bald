# Archive lookup and output pipeline experiments

The last accepted optimized result remains **50/54 comparable Wild rows** and
56/56 LLD rows (source `3e41d31b`, binary `dae2509a0ea2ee09d1a3e2e62acccfb3dc892f7fcc4d185f8dea1cc30a687946`).
Archive-tail and ripgrep still lose at eight and automatic workers. These ordinary
build experiments select the next candidate; they do not establish new Wild wins.
Reld remains unavailable as a Wasm comparator: the pinned fork rejects the Wasm flavor.

All seven trials use the same frozen ordinary source-7ffe baseline
`/tmp/bald-wasm-provider-layout-plain.4gbkl6al/provider-plain`, unchanged runner,
eight elapsed/instruction samples, two RSS samples, output identity checks and the
3% instruction guard. Each runs the 185 integration tests (nine skips), 46 GC32,
46 GC64 and 2,694 malformed-input comparisons. All passed.

| Trial | Units | Maximum instruction ratio | Decision |
|---|---:|---:|---|
| Serial source-seeded CODE | 86 | 1.01467514 | Reject: slower large rows |
| Parallel source-seeded CODE | 86 | 1.00362306 | Reject: inconsistent latency; above/partial regressions |
| Reserve final output capacity before CODE | 84 | 1.00368850 | Select for PGO; ripgrep8 33.718 → 32.286 ms |
| Refill selected archive parse frontier | 84 | 1.01402405 | Select; ripgrep8 33.399 → 32.854, pulldown8 12.161 → 11.802 ms |
| Parallel stripped-debug proofs | 85 | 1.00712373 | Reject: small gains and archive-tail regression |
| Direct single-provider domain | 16 archive + 84 Wasm | 1.01424264 | Select; archive-tail improves at all four widths |
| Overlap private output writing with validation | 85 | 1.00535624 | Select with CODE-size gate refinement below |

The archive refill addresses a cache scheduling problem: an unused speculative
member could keep the cache nonempty and prevent further parallel parse batches.
Selection remains ordered; cached parse errors are consumed only on selection.
The provider representation reuses the counts allocation when each symbol has at
most one claim, retaining full provider rows for duplicates and discarded claims.
Archive-tail instruction counts fall about 1.2%; ordinary times change from
53.539 to 51.551 ms (one), 38.919 to 36.756 (eight), 48.076 to 47.057 (two),
and 36.820 to 35.362 (automatic). Ripgrep8 regresses in this isolated trial,
33.125 to 33.986 ms, so combined optimized verification is required.

Output reservation is a best-effort checked capacity hint before CODE; it avoids
copying the whole section during later geometric growth. Output overlap prepares
a private temporary file during validation, delays I/O errors until the existing
publication point, and publishes only after complete validation and warning checks.
A targeted large valid/invalid-body test confirms identical one/eight-worker bytes
or errors, preservation of an existing output on failure, and temporary-file cleanup.

The original overlap gate used total output bytes >=2 MiB. Ripgrep8 improves
33.507 to 31.368 ms, but the isolated archive-tail8 replacement regresses
37.712 to 38.439 ms. The selected combined source gates on **CODE bytes >=2 MiB**:
ripgrep has 2,214,746 CODE bytes, while archive-tail has 1,216,006. This refinement
must be checked in the optimized full matrix. It has not been measured as a separate
ordinary build.

## Timing exclusion

The targeted publication check overlapped the beginning of the original overlap
trial's large batch: its log completed at 16:53:32.164 local, after the governor log
at 16:53:24.635. All six rows in `bald-wasm-overlap-output._8q2_7qq/large/results.json`
are excluded from acceptance. The independently isolated `large-clean/results.json`
replaces them. The later normal and large-worker batches were unaffected.
The archive preserves the excluded record and `excluded-records.json` explicitly.

## Frozen evidence

`wild-archive-and-output-records.tar.gz` is 2,700,614 bytes, SHA-256
`34f0a7b8a5d2127ffb4b06b0233603122cfdd6b08b1830b8f31e806061813336`.
Readback verifies 22 records / 356 rows and no instruction-guard failures;
**350 rows are eligible timing evidence, six are quarantined as described above**.
It includes source patches, binary hashes, build/unit/correctness logs, manifests,
raw samples, audits, decisions and diagnostic annotation of the earlier saved profile.
Raw profiling data and binaries are retained in scratch rather than duplicated here.
Draft compile/test failures are preserved alongside the repaired successful logs.

Combined source `64f0c689` includes the four selected changes. Its fresh PGO build
uses the existing fixed training corpus, keeps acceptance inputs held out, and
compares against the last passing optimized 7ffe binary. That full comparison is
pending at this checkpoint. No global PGO profile is promoted.
