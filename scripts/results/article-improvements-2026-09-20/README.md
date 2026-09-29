# Article follow-up: workers, output reuse, and audit correction

Base: `b2596139261497d5ae732eedbe2cf2ec948b7a3d`, plain release Bald.
See ../article-wild-mold-2026-09-20/README.md for the corrected comparator audit.

## What output reuse means

A reuse case leaves the previous executable at the output pathname; a fresh
case unlinks it before the timed invocation. Reuse preserves the inode and
allocated storage. This is a complete link with BALD_CACHE=off, not an
incremental link. All links still read inputs, resolve symbols, relocate and
write the executable. Warm-up and final hashes check that reuse does not
leave stale output bytes.

Fresh files supply zero-filled space. Reuse requires clearing gaps and other
bytes not fully overwritten; Bald validates and clears those regions. Fresh
output also permits speculative preparation during resolution and a streaming
writer; existing output follows a different path. Avoided allocation can help,
but the balance depends on the workload, filesystem and writer concurrency.
Clang loses ground on reuse; Godot can improve. A sampled Clang reuse profile
(`reuse-perf.txt`) showed substantial kernel spin-lock time, suggesting mapping/
page-cache contention as an investigation target, not proof of one root cause.

## Rejected experiments

- Full parallel clearing of reused output followed by the fresh writer:
  slower (`clear-experiment.json`).
- Blocking MADV_POPULATE_WRITE before writing: slower
  (`prefault-experiment.json`).
- Non-destructive early mapping/prefaulting while resolution runs: inconclusive
  on ext4; clear tmpfs regressions for Clang and Blender release
  (`early-reuse-experiment.json`).
- Disabling the reused-output background prefault helper: no reliable win
  (`no-reuse-populate.json`).
- Selecting 16 workers from a >=512 MiB pre-expansion estimate: this estimate
  normally stops at 24 MiB, so it misses the intended workloads. The full
  comparison is retained in `worker-policy.json` and the patch is rejected.

Rejected patches are retained as experimental evidence, not applied changes.

## Correctness correction

The original missing Mold exports were a readelf text-parser bug: GNU-unique
binding 10 appears as `<OS specific>: 10` with System V OSABI, shifting columns.
The corrected numeric ELF audit finds no missing GNU application exports for
either Mold build on any of the four workloads. No Mold correctness failure
was demonstrated. All four workloads pass startup smoke tests with all five
linkers, and all five linked Clangs compile and run a C program.

Wild's Clang output omits four format_object vtables exported by GNU/Mold/Bald.
That is an observable export-contract difference; it could matter to dynamic
lookup/interposition or a module depending on those symbols, but no actual
application failure has been demonstrated. It is not grounds to claim general
Wild miscompilation. Bald additionally exports 42 Blender symbols versus GNU;
extra exports are not automatically harmless either because they can affect
interposition, but no failure has been demonstrated here.

The new numeric name audit supports ELF32/64, little/big endian, and GNU-unique
binding independently of OSABI. Its regression fixtures cover the formatting
trap. It checks export names, not symbol versions or complete ABI equivalence.
Existing historical audit scripts are fixed; their archived results are not
silently rewritten and must be rerun before using affected conclusions.

## Worker selection

The first post-expansion candidate widened 12 to 16 workers at 512 MiB and
1,024 expanded objects. It improved Godot in all four output configurations,
but regressed Clang in three. The accepted candidate raises the volume cutoff
to 1 GiB, retaining Clang's existing choice. The pool is never widened beyond
available capacity; explicit thread settings retain their existing semantics.
The existing 8-worker refinement is unchanged.

A fixed `--threads=16` invocation and an automatic transition to sixteen
workers do not have identical pool lifecycles. The automatic route expands
with eight workers and replaces a precreated twelve-worker pool afterward.
That is why a fixed-count sweep alone cannot qualify an automatic policy;
the complete candidate needs a paired end-to-end comparison.

`expanded-worker-policy.json` records the 512 MiB experiment, not the final
policy. Each experiment uses balanced AB/BA full-link pairs with no concurrent
builds or benchmarks. Ratios are paired bootstrap estimates; they need not
equal the ratio of the two separately reported medians.

## Confirmed worker results (plain release, no PGO)

`final-worker-policy.json` contains 16 paired rounds for Clang and Godot in
four configurations. All Clang intervals cross 1.0. Godot ext4 fresh changes
1,199 -> 1,142 ms; ext4 reuse 946 -> 860 ms; tmpfs fresh 890 -> 838 ms.
The original tmpfs reuse cell overlapped an unrelated benchmark in a different
worktree. It is superseded by `final-worker-repeat.json`: 836 -> 757 ms,
paired baseline/candidate 1.101 [1.045, 1.125], again 16 rounds.
All comparisons validate identical output bytes; the repeated reuse case also
checks that every timed invocation preserves the output inode.

The Godot improvement is roughly 5--10% less elapsed time, depending on output
configuration. This is a local host/corpus result, not a universal 16-worker
rule. The 1 GiB threshold was chosen after rejecting the Clang regression at
512 MiB and then confirmed in a separate run.

## PGO refresh

`scripts/pgo-select.sh <prior-qualified-PGO> 1` trained a fresh profile using
the existing corpus, retaining 35,948 unchanged function records and 15 fresh
records. The article inputs are held out of PGO training. Both incumbent and
candidate profiles passed all seven instruction-count rows; the fresh draw's
worst delta was -0.001061%. Its current-source build no longer requires a
stale-profile override. See `pgo-select.log` and the gate logs.

These instruction counts do not measure parallel wall-clock performance;
application measurements are recorded separately.

## Recurring benchmark

`scripts/bench-article.py` accepts explicit control/candidate binaries and the
extracted archive root, records binary hashes and balanced AB/BA samples,
verifies the selected output filesystem, checks byte-identical executables,
and verifies inode retention for every reused-output link. Full-link caching
is disabled and links use --no-fork. This adds the article's large C++ inputs
and output-mode matrix as a reusable qualification command.

```sh
uv run --script scripts/bench-article.py \
  --control /path/to/control --candidate /path/to/candidate \
  --input-root /path/to/extracted/bench \
  --output-dir /path/to/results --name comparison --rounds 16
```

`compare.py` and `bench-article-measured.py` preserve earlier harness revisions
used by exploratory experiments. The latter needs the repository scripts
directory on PYTHONPATH when run from this report directory.

## Final PGO article results

[All final timing tables](tables.md) distinguish plain worker-only changes,
PGO versus plain baseline, and PGO versus the previously qualified PGO build.
The eight-round PGO article matrix showed a possible Blender release regression
versus plain release; a separate 24-round confirmation did not reproduce it
(469 -> 449 ms, ratio 1.033 [1.004, 1.095]). Against the prior PGO build,
Blender release is inconclusive (440 -> 446 ms, ratio 0.999 [0.973, 1.037]).
Do not generalize this into a universal PGO speedup. The final binary itself
also passed all seven instruction rows (`pgo-final-gate.log`); its hash matches
the frozen binary used for the final application measurements.

## Broader qualification

Eight paired rounds on all 144 captured links, against the previous qualified
PGO build, succeeded with no exclusions. The 135 non-LTO links have aggregate
candidate/prior 0.996 [0.988, 1.004]; the nine full-LTO links have 0.996
[0.987, 1.003]. Both are inconclusive. LTO includes linker-invoked compiler
backend work; no aggregate mixes LTO strata.

Seven primary rows had candidate/prior >1.015 with a lower 95% bound >1:
aria2, cargo-cache, cargo-msrv, fend, jless, repgrep and trunk. A separate
24-round confirmation of those projects found no statistically established
slowdown. Repgrep remains imprecise (1.047 [0.980, 1.085]); this is not proof
that every possible regression is absent. Selection and all confirmation
intervals are in `qualification-summary.json`.

Correctness replay succeeded on 144/144 links. All 135 non-LTO outputs are
byte-identical to the original plain-release Bald. Full-LTO bytes are not
compared because compiler-generated temporary names are nondeterministic.
The 14 available GNU-reference application export audits have zero missing
names, and all four selected version smoke checks pass. These are bounded
checks, not complete application test suites. The article output comparisons
also preserve identical bytes on all four workloads in fresh and reuse modes.

The full raw records are `heldout.json.gz`, `heldout-confirm.json.gz` and
`verification.json.gz`, with corresponding logs. The captured timing command
uses the frozen invocation list from
`../captured-optimization-2026-09-19/mold.json.gz` and
`--capture-root-list /home/user/reference/bald-captured-apps/capture-roots.txt`.
The confirmation uses seed 20260920 and the seven projects above.

Untimed routing records in `route-observations.json` confirm Godot's
3,620 units / 4,642,462,408 bytes switch from twelve to sixteen workers.
Clang's 5,872 units / 626,709,448 bytes stay at twelve. Phase diagnostics are
recorded separately and are not added to the timing samples.
One diagnostic pair shows Godot resolve 264 -> 212 ms and write 522 -> 509 ms;
these single instrumented observations support the phase diagnosis, not a
separate statistical speedup claim.

The 16 pool/policy unit tests, numeric ELF regression fixtures, Clippy,
Python checks, source-key check, crate-size limits and lint inheritance checks
pass. The numeric export regression is included in `scripts/test-all.sh`.
A full workspace test run was not repeated for this policy-only Rust change.

Final and experimental linker snapshots are preserved outside Git under
`/home/user/reference/bald-captured-apps/linkers/article-improvements-20260920/`.
`manifest.json` records hashes, build modes and the PGO source/profile identity.
`source.patch` contains the retained Rust change. The benchmark does not close
the entire Godot or reused-Clang gap to Mold; no safe reuse-path speedup was
found in the four tested experiments.
