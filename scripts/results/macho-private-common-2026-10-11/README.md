# Private common symbols through Mach-O partial links

Mach-O partial linking kept common sizes and alignments but rebuilt every
common symbol as a public external. A hidden variable stayed unexported in a
direct dylib link, then appeared as a public export after linking through `-r`.
This lost visibility across build stages and could expose an internal name.

Fix `1474a20acd42cc6a8d6181137d76f3cabd522d0d` carries a private bit with
merged common size/alignment and emits `N_PEXT` when every common definition
is private. A public common copy makes the merged common public, matching
Bald's existing final-link policy. Other symbol kinds retain their existing
resolution and visibility behavior. No linker-script support changed.

The new regression fails on the old release and passes on the fixed one. It
checks both input orders, all-private and mixed private/public definitions,
maximum size/alignment, one and two partial-link stages, raw output symbol
flags, and final exports against a direct link. All 13 relocatable integration
tests report passing; native runtime tests return early without a macOS SDK.
Clippy passes for the affected crate, all targets, with warnings denied.
Core and ld64-option checks add another 67 reported passing tests.

`reproduce.py` checks 48 partial-to-final combinations: arm64/x86_64, three
visibility combinations, both input orders, one/two partial stages, and both
binaries. The candidate passes every case. The baseline exposes the hidden
common in eight all-private staged cases. Four direct LLVM links corroborate
that all-private definitions do not export the variable. LLVM ld64.lld does
not implement Mach-O `-r`, so staged checks use raw symbols and consistency
with a direct link. LLVM's mixed-common visibility is order-dependent; these
checks preserve Bald's existing order-independent merge policy, rather than
claiming LLVM agreement for every mixed case.

Baseline `dcfad4dcc4036582d187a5e51f93743f37b7d324` has the same source as
its saved binary, built at `0d9cc882`; the intervening commit adds evidence
only. Both arms use `scripts/build-release.sh -p bald`. Binary/input hashes,
versions, commands, pair order, output hashes, instruction counts, and every
native timing sample are retained.

Benchmarks cover valid outputs unaffected by the bug: ordinary final and
partial links, 1/256/4,096 public commons, and 64 mixed private/public common
pairs whose merged visibility is public. Both arms must produce identical
bytes. Partial symbols have the modeled common count and visibility; mixed
pairs also have the modeled size and alignment. Re-linked outputs must export
all public commons. Incorrect all-private baseline outputs are checked
separately and never timed as valid outputs.

All compilation, structural checks, final-export checks, and three Callgrind
profiles per arm precede native timing. Each workload uses fixed 3,000 balanced
AB/BA pairs, warm inputs, fresh outputs, disabled cache, and one worker.
Every invocation drains children and verifies its output hash. A 1% latency
margin uses Holm correction at suite alpha 0.025. An inconclusive result permits
a fresh fixed-count 4,000-pair follow-up at alpha 0.025, without pooling or early
stopping.

All six comparisons clear the 1% margin without a follow-up. The worst
latency point estimate is 0.4081% slower. Software instruction-count changes
range from -0.0411% to +1.6649%; this is bounded latency overhead, not a claim
of zero extra work. `measurements.raw.json.gz` retains every sample and
`measurements.json` is the compact report. `validation.tar.gz` retains fixtures
and logs.
The initial scratch directory contained older audits. The retained input-hash
catalog is restricted to this run's generated compiler inputs; the original
broader catalog is archived separately as metadata. Timing samples, pair order,
and output hashes are unchanged. Reproduction now uses a separate directory.

After timing, main advanced to `6378fe42` with ELF/script changes. Merge
`acf59ecfea8bd102e569dd53b261124073396d29` changes no Mach-O source relative
to the measured fix. Its canonical release passes all 80 selected integration
checks and clippy. `check-merged.py` verifies exact byte equality for all 24
candidate partial/final pairs and six benchmark outputs; the result is in
`merged-validation.json`. Timings remain attributed to `1474a20a`; the merged
ELF update was not retimed.

Two bounded ELF audits were clean: 1,251 GC reachability cases, and 457 unwind
cases covering 3,199 executable images. Both use execution models and GNU ld
comparison. Their logs are retained with build, integration, clippy, regression,
and benchmark logs in the validation archive.
These audits used the saved baseline before the Mach-O fix and later ELF merge.

Reproduce with matched releases from the named revisions:

```sh
python3 scripts/results/macho-private-common-2026-10-11/reproduce.py /path/to/baseline/bald /path/to/candidate/bald --baseline-revision dcfad4dcc4036582d187a5e51f93743f37b7d324 --candidate-revision 1474a20acd42cc6a8d6181137d76f3cabd522d0d --output /tmp/measurements.raw.json
CARGO_TARGET_DIR=/tmp/bald-tests cargo test -p bald --test macho_relocatable
```

These are local Linux arm64 Mach-O cross-link measurements. Native macOS
execution was unavailable; this does not establish latency on every host or
workload. The staged visibility assertions ran on both architectures.
