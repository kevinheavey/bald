# Large-output linker-made lookup experiment

The candidate is rejected and absent from main. No new qualified source gain or Wild lead is established. Source `e5e40cb22524465e81edad0098ae7ed14d3706ce` and its predeclaration `62da18ea5` remain on `perf/cloud-linker-made`; `candidate.patch` preserves the code and focused tests.

## Source and behavior

Baseline source and ordinary release build: `30bb37cb4db5fe6779b3c82a4dc5c4bd2028e03f`. The experiment branches from that validated build to isolate one change rather than rebuild a different baseline. Later main changes remain on main. Full source revisions and exact binary hashes are in `baseline-receipts.json.gz` and `receipts.json.gz`.

The original helper scans the output list separately for each of 32 producer names. Above 256 output sections the candidate indexes only those fixed names in one pass. Smaller lists retain allocation-free searches. Both paths preserve the first matching output section even if it lacks backend metadata, the producer table's emission order, generated alignment/type/flags and empty-producer sizing.

## Predeclared decision and results

`plan.json` was committed and pushed before timing in `62da18ea5`. The primary screen has 16 independent units, 16 rounds per assignment and three one-thread cases: 3,072 links. The broader screen has eight units, four rounds per assignment and 16 cases at one and four threads: 4,096 links. All **7,168 links** complete and verify, with zero quota-throttling deltas and no active compiler accepted. The audit checks exact counts, uniqueness, frozen hashes, verification and guard receipts.

Continuation requires a primary point ratio of at least 1.02 and no broad simultaneous interval wholly below 0.97. None of the primary points reaches 1.02. No long calibration, qualification or independent-copy/reference confirmation ran. Screens never qualify a gain, and are not pooled with previous experiments. The predeclared artifact plan would use one replica per storage batch, all 48 independent replicas and balanced preparation orders; this untriggered stage contributes no evidence.

Ratios are baseline elapsed time divided by candidate elapsed time. Simultaneous 95% intervals account for the three primary contrasts:

| Case | Ratio | Interval |
| --- | ---: | --- |
| C++ debug with GC | 0.972109 | [0.950939, 0.993750] |
| Dense archive | 1.009343 | [0.977763, 1.041943] |
| 12,288 custom sections | 1.018673 | [0.990886, 1.047240] |

The section-heavy point represents about 1.8% less elapsed time but is inconclusive and below the fixed continuation threshold. C++ debug/GC points toward a slowdown, with the simultaneous interval below one; it does not establish the full practical 1% loss margin under the screen's interval verdict, and has no qualifying control or independent artifact confirmation. This result is a reason to reject the candidate, not a regression estimate for main. All three primary verdicts are inconclusive under the practical margins. All 32 corpus cells are also inconclusive under simultaneous family intervals. No qualified broad screen loss is observed; that does not establish parity or safety across the corpus.

The source comparison uses exact ordinary binaries and matching companions. Every independent unit reverses source assignments to the same two backing files and balances execution order. Inputs are warm, cache is disabled, affinity is two CPUs, and output paths/processes are fresh. The ready/go exec clock runs through parent exit. Staging, hashing, verification and output removal are outside timing. No accepted statistical cohort was retried or trimmed.

A premeasurement helper failed because the already-frozen candidate files existed. The snapshot helper now reuses existing files only after verifying their hashes against the source; it does not overwrite them. The original error is preserved, and no timing observations existed when this was fixed. Both screens subsequently ran once to completion.

## Validation and baseline failures

Candidate crate checks pass on Rust 1.99 and MSRV 1.98: one existing unit test and two new focused tests per toolchain. The tests cover all producer names, both list sizes, nonproducer generated names, duplicate first matches, metadata-less hiding, empty producer payloads, generated alignment, note type/flags and table order. Changed-crate Clippy, formatting, crate-size (619 first-party crates) and wildcard checks pass.

All 156 selected integration/cache tests pass. The default release pair builds in 9m38s and passes 28 corpus smoke links plus declined-fat/selected-slim LTO checks. A separate 56-link comparison verifies every corpus output and finds all 28 baseline/candidate output pairs byte identical at one and four threads. The primary remains static PIE and the companion dynamic PIE.

Additional linker-script suites are not all passing on this host:

- The semantics suite records 121 passing tests and 12 failures before its remaining exhaustive archive-provenance test is stopped after more than five minutes. That last test is unfinished, not passed or skipped by the runner. The interrupted invocation and all observed outcomes are retained.
- The other script suite completes with 50 passing tests and two failures.
- All 14 failing test names reproduce on the exact frozen baseline as well as the candidate (debug candidate for the 12 semantics cases, release candidate for the other two). Logs retain the actual assertions and outputs. They include alignment, note placement, dynamic payload size and script layout differences against this host's GNU ld, plus an alias execution failure. These are pre-existing differential failures, not validation passes. This investigation does not establish their underlying root cause or fix them.

The candidate's source tests and corpus identity checks validate the lookup behavior without treating those baseline failures as candidate regressions. The rejected production change is not merged.

## Diagnostic follow-up and next target

After the screen, a separate software CPU profile verifies 256 candidate links for the custom-section case. It is diagnostic only, has no controlled speedup or quota-guard claim, and is not pooled with timing data. The helper appears at about 1.48% of candidate CPU samples. Name/rank hashing, hash-table growth, chunk insertion and copying remain prominent. Comparing CPU-share percentages with a different prior baseline profile does not measure saved elapsed time.

The stronger next target is preserving and reusing full output-name ordinals across classification and packing. `PreSec::Place` stores only the first 251 distinct name indices directly. Later names use an overflow code, and `pack_file` recomputes their names/script placement, then hashes them again for chunk lookup. A file with thousands of distinct output names pays this cost for most sections. Carrying full ordinals on that structural path could remove repeated name work; packing also already knows the distinct-name count for capacity planning. Any implementation must preserve script contribution ranks, GC discard masks, first-use ordering and allocation bounds, and must pass a fresh predeclared comparison. No gain from that proposed change is claimed here.

## Main and reproduction

Main advanced through `2d93175a1`; those commits are preserved. Only this evidence is added to main. The environment's release pair is restored byte-for-byte from the validated baseline built at `30bb37cb4`; `restored-release.json.gz` records its hashes. It is not a build of later main. Rebuild `cargo build --release --locked -p bald --bins -j2` before measuring a newer main source.

Source `/workspace/tooling/bald-env.sh`. Corpus/captures are under `/workspace/reference/bench`, shared runner under `/workspace/bench-cloud`, and current frozen pairs under `/tmp/bald-linker-made-final-20261012`. Adapt paths consistently. Decompress reports into a working campaign directory before running `audit.py`. Exact helper versions, source patch, receipts and SHA256SUMS accompany the evidence. Generated crossover backing files were removed after their results and receipts were archived.

Six older frozen experiment images were gzip-compressed with decompressed SHA verification before removing raw copies to make room. `cold-storage.json.gz` identifies original/compressed paths, hashes, sizes, modes and timestamps; compressed bytes remain under `/tmp/bald-frozen-cold-storage-20261012`. Those older audits require restoring their images first. This changes storage only, not measured ELF bytes. Both current experiment pairs remain uncompressed and hash-checked.
