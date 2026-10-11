# Needed Mach-O libraries with duplicate install names

`-needed_library` promises to retain a dependency even if no symbol imports
it. Bald deduplicated dylibs by install name and kept only the first input's
load policy. When a later needed input came from another path with the same
install name, `-dead_strip_dylibs` could remove the dependency. This can omit
a library whose initializers the program needs.

Fix `0d9cc8822c558366d44c31fac1bb66e0feded883` remembers each retained
install name's output position in the existing deduplication hash table and
merges the needed bit from every occurrence. Input order, deduplication,
and other load-policy fields keep their existing behavior. No linker-script
support changed.

The new regression checks three paths to the same install name: no needed
request and a needed request at each of the three positions. The old release
fails when the needed request comes after the first input; the fixed release
passes. All 40 Mach-O ld64-option tests, 27 core tests, and five option-output
checks report passing, and clippy passes. Two option-output bodies require
native macOS and return early on Linux; native runtime assertions are conditional.
`reproduce.py` also cross-links this matrix for arm64 and x86_64 with the
baseline, candidate, and LLVM ld64.lld: 24 checks. Candidate and LLVM retain
exactly one dependency whenever any occurrence is needed, and none otherwise.
The old release incorrectly drops the later needed inputs on both targets.

Baseline `b416e724ca69b563020a142c4d38c9a19bd530d5` has the same source as
its saved binary, built at `8c92f9da`; the intervening commit adds verification
artifacts only. Both arms use `scripts/build-release.sh -p bald`. Binary/input
identities, versions, commands, output hashes, instruction counts, pair order,
and every timing sample are retained.

Performance checks cover valid outputs unaffected by the bug: zero dylibs,
one dylib, three duplicate dylibs, 128 distinct stub dylibs, and 128 duplicate
stub dylibs with the needed request first. Outputs must be byte-identical
between arms and must have the modeled dependency count. Incorrect old outputs
are checked separately and never timed as valid outputs. Three Callgrind
profiles per arm precede native timing. Each workload uses a fixed 3,000
balanced AB/BA pairs, warm inputs, fresh output, disabled cache, and one worker.
Each invocation drains children and verifies its output hash. A 1% latency
margin uses Holm correction at suite alpha 0.025. An inconclusive comparison
permits a fresh fixed-count 4,000-pair follow-up at alpha 0.025, with no pooling
or early stopping.

All five comparisons clear the 1% margin without a follow-up. The worst
point estimate is 0.0158% slower. Callgrind instruction changes range from
-0.1904% to +0.0454%; this is bounded overhead, not a claim of zero cost.
`measurements.raw.json.gz` retains every sample; `measurements.json` is the
compact report. `validation.tar.gz` retains fixtures and logs. Library-input
hashes supplement the initial harness's object/stub hashes in `validation.json`.

Two other bounded audits were clean: 804 TLS cases across x86_64, aarch64,
and riscv64 checked against an independent execution model and GNU ld, and
44,637 COFF mutation runs with no crash, panic, or hang. Their logs are retained.
Native macOS execution was unavailable; dependency load commands were checked
on Linux. Measurements establish local cross-link latency, not behavior on
every host or workload.

Reproduce with matched releases from the named revisions:

```sh
python3 scripts/results/macho-needed-duplicates-2026-10-11/reproduce.py /path/to/baseline/bald /path/to/candidate/bald --baseline-revision b416e724ca69b563020a142c4d38c9a19bd530d5 --candidate-revision 0d9cc8822c558366d44c31fac1bb66e0feded883 --output /tmp/measurements.raw.json
CARGO_TARGET_DIR=/tmp/bald-tests cargo test -p bald --test macho_ld64_options
```
