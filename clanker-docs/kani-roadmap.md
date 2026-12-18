# Kani roadmap for Bald

This milestone covers linker correctness properties selected at
[946349e055](https://github.com/kevinheavey/bald/commit/946349e055bb643bbd4fa031fa442d8707ee88bb).
The unit of progress is one stated property. Keep this list fixed through the
milestone. Give newly discovered properties a separate list unless they
invalidate a claim here. A crate split or an extra harness changes no score.

The original 105 core properties now comprise **104 active properties**
(67 S and 37 A) and one retired A property. Commit `99d9fe471e` removed
the PE graph cache after PUB7 passed in `761ae2b37c`. Its historical run
is recorded below. All **67 S and 37 A** claims passed within their
recorded bounds, with a production fault caught for each. Results span
multiple revisions. The six B and six C properties are outside the
milestone.

The [GNU export lookup follow-up](kani-gnu-lookup.md) combines ordering,
serialization of four ELF sections and lookup outside this milestone.
The [cross-stage proofs](kani-compositions.md) extend that work to ELF
headers, relocation tables, incremental repair, section liveness, branch
placement and PDB streams. Their bounds and results are recorded separately.

The [ELF history certificate](link-certificate.md) combines ordinary
binding, archive selection, section GC, relocation and fallback proofs
with offline validation of actual incremental and fresh executables.

## Original work order

1. **Patch admission.** PUB1, PUB2, PUB4. Check the bytes a repair may touch,
   the outstanding binding obligations, then the rows admitted to the cache.
   Require successful replay and clean refusal. Compare one accepted edit and
   one declined edit with fresh links.
2. **Allocation and read boundaries.** PDB1, MEM6, MEM3. These have small
   independent oracles and concrete branch boundaries. Start from the
   [MSF page tests](../crates/bald-pdb-msf-write/tests/pages.rs) and the
   signed and unsigned final-byte rules. Capture both sides of each boundary.
3. **Prove a write schedule once, then check the callers.** INIT1, MEM1,
   INIT16, MEM2, LAY2. First prove counts and prefix intervals. Then check
   each production caller supplies those counts and uses the assigned slots.
   A proof of the primitive alone cannot discharge a caller.
4. **Resolve and encode the same target.** RES1, RES4, PE1, ELF1, WAS4,
   MAC1. Follow selected ownership through an observable value, destination
   or emitted byte. Select cases where a wrong result could silently link.
5. Finish the remaining S rows before the remaining A rows, in document order
   within a tier. If one needs an upstream lemma, work on that prerequisite
   first. Keep the original row open. B work is optional. C rows record the
   appropriate alternative evidence.

## Accounting and exit criteria

Run `python3 scripts/check-kani-roadmap.py` to check references and count
the rows in the working tree. Add `--open` to list outstanding S and A
rows. Run the actual proofs separately with
`python3 scripts/kani.py bald-CRATE` and the pinned Kani toolchain.

- **S** covers silent output errors, invalid ownership, incomplete
  initialization and publication of stale state. **A** covers important
  algorithms and format or dialect rules with independent oracles. **B**
  covers lower return refinements. **C** covers questions better answered
  by an external tool, integration test or measurement.
- **Open** means no matching check was identified for the stated claim.
  A link can document related work that checks a different path.
  **Partial** means some part, smaller case or helper has evidence.
  **Sufficient** means the named bounded claim has passed. **Unsuitable**
  means Kani would have to assume the behavior of interest.
- At the original `5a16c1fbb6` snapshot, S had 1 sufficient, 25 partial
  and 41 open properties. A had 13 sufficient, 13 partial and 12 open.
  That gave **14 of 105 core properties**. The checker reports current
  counts for the active rows. Track S and A separately. The 6 B and 6 C
  rows do not enter the denominator.
- Close a row only with a linked production path, an independent oracle,
  stated bounds and assumptions, reachable witnesses for the material
  branches and a passing Kani run with unwind checks enabled. Record the
  revision and the remaining exclusions. If wider inputs change the result,
  keep the original bounded result and reopen the broader obligation.
- Before closing a property, run the unchanged harness and then make a
  plausible error in the production path it claims to cover. Require a
  counterexample at the intended check. Record the edit, harness, revision
  and result. A build failure, timeout, unwinding failure, unreachable
  witness or unrelated panic is inconclusive. Restore the original and
  repeat after any proof changes. Keep deliberate faults out of release code.
- For multi-stage claims, also try breaking the handoff between stages.
  A passing component proof cannot establish that its caller supplies the
  right input or uses its result. If a relevant change survives, reopen
  the row until the strengthened proof catches it. Explain equivalent or
  out-of-scope changes separately.
- For parallel writes, prove index sets and per-slot initialization with
  symbolic partitions. Check order independence or disjointness explicitly.
  Retain native multi-worker tests for scheduling, synchronization and drops.
  A stub can supply inputs or an external lookup. It cannot choose the
  result being checked. Test the real integration path as well.
- Split expensive checks by control-flow case before reducing bounds.
  Keep a counterexample as a small regression test and rerun the proof.
  Check optimized code and representative before/after benchmarks for any
  production change on a hot path.
- Stop when each core claim is sufficient. If a claim proves unsuitable,
  record the blocker, replacement evidence and residual risk in the row.
  Count it separately as an explicit exception and require a decision
  before retiring it. Never silently drop it or count an exception as a pass.

## Mutation review

PUB2 was partial on review of `2b16ad46cb`. The two-step harness resolves
the old and new rows itself. It can therefore miss a caller that resolves
the old row twice. Neither the pending-plan rejection check nor the native
refusal sequence establishes that the selected repair reaches the plan
before the production transition clears the pending changes.

The initial review on `2b16ad46cb` also exercised the fourteen earlier
core claims and OPT6. Each selected fault reached a matching assertion.
For ELF9 and ELF10, Kani initially reported a shared formatting panic.
The rerun based on `15bd3808be` uses direct assertions. Taking the minimum
object ABI now identifies the merged-flags check, and swapping the Thumb
branch J bits identifies the decoded kind and destination check. The
unmodified harnesses passed. These are sensitivity checks for specific
errors, not evidence that all incorrect implementations are excluded.

On the change based on `4a71a4407b`, the old PUB2 harness still passes if
`prepare` resolves the old row twice. The new two-step harness compiles
the production [transition](../crates/bald-elf-incr-endbr-scalar/src/prepare.rs)
with one section, no competing outputs and no landing pads. The same edit
fails both the missing-binding and write-decision assertions. The oracle
checks the whole ET_EXEC field at offset zero or one and feeds the result
and reference into the second edit. The older check retains arbitrary
offsets. Reversing the sign in `BoundTarget::value` survived as expected
for this slice. That method feeds loader and fragmented writes, outside
the whole-field claim. Transfer into the file plan and publication
remained open at that revision.

INIT16 now includes both one and two chunks. Losing the per-job cursor
increment fails unique initialization. Dropping the chunk prefix update
fails agreement with the per-file cursors. MEM6 now reports the unsigned
result and cursor comparison directly for an oversized tenth digit.
All three unchanged harnesses passed with Kani 0.68.0 and all witnesses.
Optimized x86-64 assembly comparisons with `2b16ad46cb` found identical
instructions including operands for the scalar and output-build crates.
An earlier callback-based repair refactor was discarded after a slowdown.

The RES1 and RES4 follow-up based on `0f76166adb` passed with Kani 0.68.0.
RES1 now writes and reads the real occurrence's shard-local number, with
either numbering of two colliding names. Reading the wrong half of the
word changes the winner. The table's assignment of unique numbers remains
an input contract. The native shard test exercises the actual table.

RES4 now compares all eight inline target variants. The pool proof checks
two absolute targets with arbitrary values and addends outside the signed
60-bit range. Shifting a pool index one bit too far aliases the slots and
fails semantic equality. The sequential proof uses an uncontended lock
in place of Rayon's blocking section. Allocation, encoding, indexing
and lookup use the real pool code. Other wide variants, comparisons
between wide and inline records and concurrent insertion remain covered
by native tests only. The attempted combined proof exhausted its memory
budget and is excluded from the evidence.

The final checks based on `2e8080b36b` also ran the 16-page PDB path,
the overlap-permitted repair path and the real scalar write append.
Losing the first queued write fails the expected count. The second edit
uses the queued value, including a witness where no write is necessary.
The old-row mutation still fails. PUB2 still needed a check of the
caller that clears the list and publishes the file plan.

The [caller](../crates/bald-elf-incr-endbr/src/transitions/prepare.rs)
now runs with one pending route. Passing the old row twice fails the
acceptance check. So does allowing an unmatched route to be cleared.
The successful first step establishes the retained bindings and field
value that the next step consumes. The separate scalar proof chains both
edits directly. This closes PUB2 within the whole-field bounds below.

### Replaying the review

The [catalog](../scripts/kani-mutations.tsv) records one literal production
edit, linked harness and expected assertion per case. Each listed case
passed cleanly and then failed at that assertion during this review.
Results accumulated across the revisions recorded here and under
**Verification runs**. A catalog check alone does not rerun Kani on HEAD.
A case suffix distinguishes extra checks of the same property. It never adds a
property to the milestone. The catalog covers every sufficient row.
Its scope is limited to the recorded faults and bounded claims.

Run `python3 scripts/kani-mutations.py --check` to check coverage and edit
locations in the working tree. The roadmap checker runs this inexpensive
check as well. With Kani 0.68.0 installed, run
`python3 scripts/kani-mutations.py RES1 PUB2.rows` to replay selected cases
in a temporary archive of HEAD. Omit selectors for the full serial run.
The runner checks every baseline witness, requires the named assertion
in the linked proof file and reports all surviving or inconclusive edits
before returning failure. Cases sharing a proof file and harness use one
clean baseline in that archive. Each edit is still applied separately.
Use `--list` for a dry run and `--exact` to select a single case without
its suffixes.

On pull requests, the [Kani workflow](../.github/workflows/kani.yml)
checks this index and the catalog. It follows workspace dependencies to
select affected proofs and replays the associated mutations. Preview the
selection with `git diff --name-only --no-renames -z BASE HEAD | python3
scripts/kani-changes.py --base BASE` at the target revision. Replace
`BASE` with the starting commit. New local workspace paths, local version bumps
and local entries in Cargo.lock follow the corresponding changed package
manifests. Witness edits in `kani-covers.toml` stay scoped when every
updated table belongs to a changed crate and no table was removed.
Other workspace settings, external dependency changes and an unavailable
base still call for a full run.

New evidence in a changed proof file follows that suite. Adding a
mutation or editing its replacement, assertion or witness count also
selects the proof file and its consumers, even when only the catalog
changed. Removing evidence or a case, moving an existing proof link or
changing a case's source or harness triggers a full run.

Pushes to main do not run the workflow: main is pushed to often, and the
nightly sweep checks everything at the head of main. To check a batch of
main commits sooner, dispatch the workflow or pass the last checked SHA
to `python3 scripts/kani-changes.py --since-green SHA` to preview the
selection along the first-parent history. If that SHA is missing or more
than 128 commits behind, it selects every check.

Update shard estimates in [kani-timings.toml](../scripts/kani-timings.toml).
Timing changes and line-number corrections to roadmap links leave the
selection unchanged. The planner still validates the roadmap and catalog.
Add `--matrix` to preview job assignments. For smaller mixed changes the
planner tries up to nine jobs each for proofs and mutations. It keeps mutations
that share a baseline together and chooses the fewest runners within two
minutes of the fastest estimated plan. The slowest job must also fit the
time estimate for the previous split of six suites or five cases per job.

The 175 suites without individual estimates averaged 22 and 20 seconds in
Actions runs 49621559645 and 49626612068. The planner now budgets 20 seconds
for each. On the full catalog the updated estimates move one of the 18
runners to mutation replay, giving ten proof jobs and eight replay jobs.

Within a shard, `--parallel` groups up to four small suites in one Kani
invocation. Only suites in `SHARED_RUN` are eligible. Required witness
counts still force a separate invocation. Across ten local groups from
the full matrix, batching reduced the combined time from 359 to 292
seconds. All 53 harness reports matched. Adding ten more short suites
reduced the combined time for six affected groups from 150 to 138
seconds and from 178 to 160 in a repeat. Both trials used TCMalloc
and preserved all 40 harness reports in those groups.

Adding 29 short suites to the batches reduced combined local runner
time for the affected suites from 576 to 488 seconds across nine jobs.
All 112 harness reports matched. Repeating the comparison with all 67
eligible suites on the revised ten-job schedule took 629 seconds before
and 547 after, with 119 matching reports. Three pairs of packages with
identical test filenames also produced the same nine reports together
and apart.

Use individual timings for those 29 suites and for 21 others that took
at least twice the 20-second default. Replaying the 333 suite timings
from run 49751306657 with the new estimates reduced the longest of ten
proof jobs from 28m33s to 26m39s in simulation. This divides existing
batch times evenly among their suites, excludes setup and gives no
credit for additional batching or faster RELR proofs.

The scheduled run checks every suite. To repeat the full review on a
single revision, dispatch **Kani proofs** with mutation replay enabled.
For full reviews and large batches that would fill all 18 runners, the
planner tries every split between proof and mutation jobs and minimizes
the longest estimated job. It compares packing by total replay time
with charging exclusive replays once per worker since they occupy the whole runner.
Each runner's estimate adds exclusive replay time to the slowest worker's
load. In runs 49110011036 and
49113448224 the proofs used 250–269 runner minutes and the mutations
245–248. With six proof jobs and twelve mutation jobs, the slowest proof
job took 68–71 minutes while every mutation job finished in under 29 minutes.

When no mutations are selected, the planner can spend the same 18-job
budget on proofs. It still chooses the fewest jobs within two minutes
of the fastest estimate. For the 333-suite catalog that gives 16 jobs
and 287 Kani invocations, up from nine jobs and 286 invocations. Replaying
nine Actions timing histories from runs 49626612068 through 49968694707
reduced the median longest shard from 32m52s to 18m48s in simulation.
The comparison distributes each batch's time equally among its members,
uses the planner's estimates for missing or failed suites and excludes
queueing, setup and changes in repeated dependency builds. The extra
jobs each need their own container and toolchain setup.

CI uses `--parallel` to replay independent mutations in up to three copies of
the same archive, each with a separate Cargo target directory. Workers
take the next harness from a shared queue, longest estimate first. Each
worker runs all edits sharing that baseline. Response expansion, PDB MSF,
GNU lookup and PE exclusion replays run alone to limit peak
memory. Local replay remains serial unless requested.

The scheduler underestimated X25 and overestimated several short groups
that share a baseline. We updated 38 estimates using the median group
time from runs 49653928728, 49661498055 and 49670538548. Replaying the
three-worker queue with those recorded durations reduced the simulated
slowest mutation shard from 1,610, 1,460 and 1,706 seconds to 1,457,
1,321 and 1,481. On a separate run (49746684828), it fell from 1,779
to 1,460 seconds. Both plans used eight mutation jobs and ten
proof jobs. This comparison holds case durations fixed, including X159,
and excludes runner setup.

The next update uses medians from five runs (49653928728, 49661498055,
49670538548, 49746684828 and 49751306657) for six proof suites and
68 mutation groups. Each estimate differed from the median by at least
45 seconds and 20%. For example, the three queue mutations share a
baseline and took a median of 514 seconds together. Budget 130 seconds
for each of the four invocations. Keep separate estimates for suites
and cases whose verification settings changed after the sample.

On run 49762713591, mean absolute error for the updated estimates fell
from 52 to 14 seconds per proof suite and from 58 to 11 seconds per
mutation group. With those recorded durations, the longest simulated
proof job fell from 1,613 to 1,329 seconds and the longest simulated
mutation job from 1,667 to 1,408. This simulation divides the time of
each existing proof batch evenly among its packages, replays the
three-worker queue and excludes setup. Build reuse and runner speed
can change when the jobs move.

X159 compares the last byte of a predecessor with the start of RELRO.
Two addresses share a power-of-two page exactly when their XOR is less
than the page size. Setting the offset bits and adding one in 128 bits
gives the next boundary even on the highest page. A separate Kani check
proved both expressions equivalent to the original shifts for arbitrary
64-bit addresses and all 64 shifts. The local clean and faulty replay
took 145 and 124 seconds in two trials, down from 343 and 255. All four
witnesses remained reachable and the fault still failed at the expected
address. The disjoint preview still dominated the full patch suite.

On two sets of four local CPUs, going from two to three workers reduced
replay time for the same 14 mutations from 276 to 247 seconds and from
362 to 286 seconds. All 14 failed at the same assertions in every run.
Peak sampled resident memory across workers rose from 5.2 to 5.8 GiB.

With three workers on four local CPUs, the shared queue reduced replay
time from 301 to 261 seconds for X130–X150 and from 373 to 335 seconds
for X70–X90. All 42 mutations failed at the same assertions.

The Kani matrix loads Ubuntu's minimal TCMalloc for the assigned checks
only. In paired local runs with four logical CPUs per process, the
parse-a, argument-value, resolver extraction, lazy layout, Wasm type
and ENDBR suites took 865 seconds in total, down from 1,074. All 31
harness reports matched, including assertion and cover counts. The
largest individual process peaked at 3.56 GiB, down from 4.38 GiB.
A parallel replay of 14 mutations took 355 seconds, down from 409,
and caught all 14 at the same assertions.

After loop discovery, `--parallel` runs up to three compatible harnesses
for GC and PE suffix ordering, four for GNU hash and two for PDB MSF.
Each binary must retain its own loop bounds, including defaults.
Harnesses with required witnesses run in separate groups from ordinary
checks. The runner matches each result to its worker and checks the
required count for each fully qualified harness name.

With four local CPUs and TCMalloc, the GC, GNU lookup, PE suffix and
PDB MSF suites took 340, 269, 218 and 92 seconds, down from 548, 394,
276 and 102. All 25 assertion and cover reports matched. The largest
observed sum of resident memory across the verifier processes rose from
5.0 to 7.1 GiB on the GC suite.

In a later paired run on four CPUs per checkout, three GC workers
reduced the suite from 376 to 261 seconds. All five proofs reported
the same 12,470 checks and 17 witnesses. Sampled peak memory rose
from 7.7 to 9.6 GiB. Four workers reached 11.1 GiB, so we kept three.
Mutation replays still check one harness per invocation.

For GNU hash, skip SAT preprocessing for the pair of lookup proofs
with explicit loop bounds. Run the seven remaining proofs with up to
four workers. Using populated Cargo targets on four CPUs per side,
the suite took 174 seconds instead of 222. All 38,903 checks and
21 witnesses matched. Sampled peak memory fell from 3.8 to 3.5 GiB.

For PE suffix ordering, run the two name proofs with final placement
using the default array encoding, as in their mutation replays. Keep
whole arrays for the span proofs because CBMC 6.11 loses a moved span
in the removal case. The three-worker group reduced the full suite
from 209 to 181 seconds on four local CPUs. Peak sampled memory grew
from 3.8 to 5.6 GiB. All six reports matched, with 5,450 checks and
23 witnesses.

On Linux with Kani 0.68, MiniSat without SAT preprocessing reduced
verification time for X196 from 333 to 251 seconds and X213 from 259
to 172 seconds. Both retained their witness counts (7 and 6), and both
mutations still triggered the expected assertion. Peak memory fell by
about 2 GiB per harness.

X196 has at most two keys per checked map. Give this fixture two slots
and keep six for WAS2. Three unwind steps suffice for each X196 loop
except the 25-byte ABI name comparison. Use the standard comparison
with a separate bound of 26 for `memcmp` in proofs and replays. The
comparison replaces the byte equality stub, so the generated check
count changes from 1,664 to 1,576. All seven witnesses remain reachable.
Omitting the separate bound failed an unwinding assertion. Keep the
stub in WAS2, where the standard comparison was slower.

X196 took 28 and 37 seconds locally, down from 143 and 190. Sampled
peak memory fell from 5.3 to 1.1 GiB. Replaying X196 alongside X46
and X47 took 110 seconds on four CPUs, down from 188 with X196
alone after the other two. All three edits failed their expected
assertions and combined peak memory rose from 4.6 to 5.0 GiB.

For parse-a, four MiniSat workers reduced two local runs from 304 and
271 seconds to 264 and 248 seconds. All 17 assertion and witness reports
matched. The X121 replay still caught the mutation, in 116 seconds
including the baseline, down from 132.

Thread selection scans five possible radix prefixes and at most four
operand bytes. Six unwind steps reduced two local runs from 150 and
261 seconds to 93 and 116. All 814 checks and the ThinLTO witness
matched. Inverting the explicit-job override failed the error assertion.
Keep the six concrete spelling branches. Passing a symbolic string
through a single call failed the byte comparison for the saved operand.

The ELF diagnostic proofs need at most eight input results or six
reports including the option error. With unwinding assertions enabled,
bounds of nine and seven reduced the diagnostics suite from 343 to 286
seconds locally. Four MiniSat workers without SAT preprocessing took
263 seconds with the old bounds and 185, 198 and 289 with the new ones.
The trials shared a machine with other checks. Peak sampled memory fell
from 9.8 GiB to 4.7–5.3 GiB. The seven proofs kept all 4,839 checks and
13 witnesses.

Seven parse-b harnesses now fail if a handler displays a backtrace,
keeping symbol resolution out of their verification inputs. The eight
proofs took 168 seconds on four logical CPUs with three workers, down
from 335 before these changes. On another four CPUs, the updated
proofs took 293 seconds with two workers and 221 with three. Peak
sampled memory rose from 3.4 to 4.7 GiB in that comparison. All 20
witnesses remained reachable. Making `-z now` clear the binding flag
failed the loader keyword assertion.

Keep the COFF error-limit handler and the independent split at the
colon inside each concrete fixture branch. Selecting a string first
made the proof run out of memory in Actions run 49670538548 and
exhaust a local 15,000,000 KiB virtual memory limit after 191 seconds.
On the same four logical CPUs the revised suite took 69 seconds with
2.4 GiB peak sampled resident memory. Both witnesses remained reachable.
Retaining an earlier error and changing the fallback limit to 21 failed
the saved-operand and numeric-limit assertions respectively.

Keep the report-value scan after the fixed `-z` keywords. An earlier
scan made CBMC run out of memory on `lld_z_pair_transition` in Actions
run 49594129141. Moving the match arm left the proof and unwind bounds
unchanged. The five argument-value proofs took 111 and 122 seconds in
two local runs, with peak memory near 2.5 GiB.

Fail on backtrace formatting in the trace-file operand proof and
the two argument-value transition proofs. On four logical CPUs with
TCMalloc, parse-a took 230 seconds instead of 244. The five argument-value
proofs took 68 seconds instead of 103, and their sampled peak memory
fell from 2.7 to 1.4 GiB. All 27 witnesses remained reachable. Ignoring
the trace-file operand, clearing the binding flag for `now` and disabling
packing for `pack-relative-relocs` each failed the expected assertion.

For INIT17, both iterators collected by the sequential scheduler have
exact lengths. Check the lower size hint against the count and use it
as the slice length. With the count alone, the full-chunk baseline
exceeded 55 GiB before it was stopped. With the checked hint, all three
relocation ordering proofs finished in 40 seconds with a sampled peak
of 3.6 GiB. All five witnesses remained reachable. Undercounting a
repeated category or dropping the unpaired tail still failed the
single-writer assertion.

MiniSat reduced the local response suite from 1,533 to 817
seconds with identical assertion and witness counts on all 19 proofs.
All 19 response mutations were caught. With TCMalloc and four logical
CPUs, two workers reduced proof time from 644 to 334 seconds. A repeat
through the CI command took 362 seconds. Assertion and witness counts
matched for all 19 harnesses in all three runs. Peak sampled resident
memory across verifier processes rose from 7.6 GiB to 9.3 and 9.7 GiB.
Keep the two-worker cap and run response mutations alone.

On Actions, the response suite took 522 seconds in run 49653928728
after enabling two workers, down from 919 in run 49640437227. Of the
response proofs, only DRV3.cli and DRV3.native produced substantially
smaller verifier inputs when backtrace formatting was replaced by a
panic. Replaying those two mutations with their clean baselines took
126 seconds locally, down from 222. Both still failed at the expected
assertions.

The PE and Mach-O option proofs check parser state and diagnostics
without displaying a backtrace. In 18 harnesses, replace the backtrace
formatter with a panic so any attempt to use it fails verification.
This excludes symbol resolution from the generated checks. A blanket
bound of 24 pushed the PE splitter experiment past 12 GiB before it
was stopped.

With four local CPUs and TCMalloc, all ten PE proofs finished in 438
seconds. The original loop discovery and first six proofs alone took
over 710 seconds. The last four picked up the change on recompilation,
so only the first group provided a baseline for that experiment.
The original hosted suite took 850 seconds in run 49653928728.

Keep the PE splitter at two outer iterations and discover its byte
search loop separately. The other five address proofs can unwind 24
times throughout. Bound the shared `memcmp` at 32 to accommodate the
MinGW version proof. Verify all ten together and require the five
explicit witnesses. On four local CPUs, four workers reduced the
suite from 459 to 380 seconds. Limiting loop discovery to the splitter
reduced it to 215 seconds with identical assertion and witness counts.
A repeat with mandatory witness checks took 183 seconds. Peak sampled
memory rose from 2.9 to 4.6 GiB. An off-by-one delimiter and an inverted
NX flag failed the splitter and NX assertions respectively.

For `bald-output-dyn-relocs`, four workers took 203 and 176 seconds
on two sets of four logical CPUs, down from 375 and 257 with two
workers. Peak sampled memory rose from 4.5 and 4.6 GiB to 6.8 and
6.3 GiB. All 17 assertion reports and 72 witnesses matched.

For `bald-elf-replace-relr`, four workers reduced local verification
time from 228 to 125 seconds and from 154 to 109 seconds on two sets
of four logical CPUs. Three workers took 117 seconds on the second
set. Peak sampled memory rose from 6.5 to 9.6 GiB with four workers.
All 15 harnesses produced the same 10,278 checks and 40 witnesses.

The ten Mach-O proofs took 362 seconds before the change and 205
afterward. Allowing two compiler processes and three verifier workers
reduced that to 143 seconds. A second comparison on four other CPUs
took 144 and 106 seconds. Sampled peak memory fell from 6.5 to 3.1 GiB
in the first comparison. All five PE and 14 Mach-O witnesses remained
reachable. Inverting the PE NX flag and ignoring the Mach-O flat
namespace switch each failed the corresponding state assertion.

On four local CPUs, the resolver extraction, veneer, ENDBR, Wasm table
and AArch64 memory tagging suites together took 814 seconds with the
same MiniSat settings, down from 938 seconds. Assertion and cover counts
matched across all 13 proofs. Their 11 mutation replays fell from 2,472
to 2,107 seconds in total, including clean baselines. All were caught.
Keep the five PE address proofs in separate binaries. Combining them
saved 61 seconds out of 1,154 but raised peak RSS from 3.0 to 7.9 GiB.

Using MiniSat without SAT preprocessing also reduced local times for PDB
type indices (106 to 55 seconds), veneer bins (149 to 116) and merge
bounds (99 to 81). All seven harnesses retained their assertion and
cover counts. The largest sampled sum of resident memory across a suite's
processes fell from 6.1 to 3.1 GiB. The five mutation replays fell from
802 to 612 seconds combined and all five failed at the same assertions.
Keep the default solver for call
graph sorting. It finished in 101 seconds and both MiniSat trials were
still running when stopped after 223 seconds.

For the ELF loader string and native output conflict proofs, using
explicit arrays without SAT preprocessing reduced local suite times
from 510 to 391 seconds and 247 to 231 seconds, respectively. All
43,872 property results matched, including 18 named witnesses.

With `--parallel`, these two suites use four Kani workers after Cargo
compiles up to two test binaries at a time. Kani's terse output omits witness
descriptions, so the runner checks a temporary JSON report for complete
results and all 18 required witnesses. On four local CPUs with TCMalloc,
the suites together took 671 seconds with one worker, 442 with two and
376 with four. All 43,884 property results matched across the three runs.
Peak sampled resident memory for the loader suite rose from 3.6 to 5.4 GiB.

On four logical CPUs, failing on backtrace formatting reduced the
loader-string suite from 228 to 166 seconds and the native argument
suite from 195 to 135 seconds. Compiling in pairs brought those times
to 144 and 100 seconds. The ten harnesses retained their assertion
counts and all 18 named witnesses. Dropping a filter and changing a
diagnostic byte failed the corresponding assertions in separate runs.

## Verification runs

- Based on `c9286ed143`, Kani 0.68.0. OPT2 passed 12/12 covers
  across eight harnesses. Splitting by section order and requested ID
  kept each decoder run near 2.2 GiB. The encoder matches a fixed layout
  at every byte, including alignment gaps and trailing canaries. The
  [decoder](../crates/bald-layout-bin-merge-scan/src/cached.rs#L5)
  reads that same layout with two arbitrary hashes, all 16 shards and
  independent hash flags. A separate proof compares the grouped
  offset check with production on every 17-word table. File lookup
  and section lengths are fixtures (IDs 7 and 11, lengths 64 and 0).
  This excludes encoding at the larger width and arbitrary corrupt blobs.
  The older two-fragment check needed five iterations for four-byte
  comparisons. Checking invalid widths separately kept the valid layout
  tractable. Incorrect alignment, hash flags, section selection, fragment
  bounds, offset ordering and width acceptance all failed as expected.
  The decoder extraction preserved the optimized x86-64 instruction
  sequence after normalizing labels and symbols. Median lookup times
  were 20.26 and 20.18 ns before and after in 61 paired local runs.

- Based on `8a515d15c3`, Kani 0.68.0. OPT1 passed in 202 s with
  all five covers. The new proof uses six independently ranked keys and
  a fresh replacement (signed ten-bit score, three bits each for source
  and destination). A symbolic slot checks the entire flat-list relation
  by universal quantification. The push stub asserts spare capacity.
  Arbitrary initial ID permutations, reallocation and longer histories
  are outside the claim. Popping the tail, skipping the replacement sift
  and recording an ID as a position each failed its intended assertion.

- Based on `314cd62d1b`, Kani 0.68.0. OPT3 passed 5/5 covers across
  CPUs 62–65 with both cross-word pairings, every affinity subset,
  every positive cap and a probe over all 1,024 Linux mask positions.
  Scanning only the four IDs leaves real libc mask operations intact.
  Allowing one extra representative or wrapping seen IDs into the
  first word failed. The six-CPU checks still passed both covers.
  A full-width native scan checked 96 combinations. No kernel calls
  or sysfs parsing were modeled. Optimized x86-64 assembly was identical.
  OPT4 passed 4/4 covers on arbitrary 16–23 byte names with independent
  lengths, 3/3 on 8–15 byte strings with one word and variable tails,
  and 1/1 on the original nine-byte proof. Reversing length precedence,
  skipping the first byte after the peeled head or leaving the right
  tail unfolded each failed comparison with scalar order. The new
  checks exclude raw comparison and longer names.

- Based on `3c84044a1b`, Kani 0.68.0. DRV3 passed 27/27 covers
  across 18 harnesses, including both prior native filename cases.
  Five fixed Unix ld.lld commands cover a nested file, an empty
  child, escaped missing and readable markers, and a missing parent.
  The CLI check observes the initial state. Five outer and four child
  transitions check the input marker, depth, flags, stored bytes,
  decoded text and spans at the handoff. Each child has its own
  reachability check after the assertions. Separate checks connect the
  seven readable tokenizer states and both escaped words to these
  transitions. The shared expansion loop must yield exactly the expected
  count and bytes at every position, including the resumed tails.
  Wrong initial or child depth, lost literals, truncated or overlong
  input, incorrect escape advancement and dropped or reversed tails
  each failed the corresponding assertion.
  The proofs use fixture reads, ASCII conversion, a scalar byte search,
  checked capacities, three stack slots and up to five output spans.
  Exact I/O traces, allocator internals, diagnostics, other dialects
  and arbitrary nesting are outside this claim. The native suite passed
  22 tests including real escaped, empty and missing files. All 128
  optimized x86-64 functions matched after symbol normalization. Median
  paired times for short, wide and quoted inputs differed by less than
  0.5%, within the observed same-binary variation.

- Based on `5d7b8aeaf4`, Kani 0.68.0. WAS3 passed 3/3, 2/2 and 3/3
  covers on three fixed layouts of three segments. The production
  constructor and lookup share source with the harnesses. For every
  u64 query, check both sorted ranges, the overlap flag, all three
  end writes in order, the label even when hidden, and the final owner.
  Overlap selects the first input, an adjacent start beats the prior
  end, and omitting an empty range cannot renumber a later owner.
  Incrementing an owner, taking the maximum, looking up ends first
  and using the compact range count each failed the intended check.
  Kani projects the map onto the query key. Matching writes use one
  real BTreeMap insertion followed by in-order value replacements.
  This assumes other keys cannot affect that lookup. Native tests
  compare 1,296 projections against ordinary insertion and exercise
  all three production layouts. The separate symbolic range proof
  passed 3/3 covers. Tree internals, destruction and other layouts through
  the constructor are outside this check. The release implementation
  retains the same map and all 107 optimized x86-64 function bodies
  matched after normalization.

- Based on `7bd9d9d360`, Kani 0.68.0. RES5 passed 3/3, 2/2 and
  4/4 covers. One eager consumer and two unique archive providers
  vary strong versus weak demand, an earlier definition and a later
  dependency. Check the definition map, roots and member slices at
  planner entry, then each cached reference list including a repeat
  lookup. Given those exact inputs every accepted plan matched serial
  demand for the live set, count, order and load metadata. Earlier
  demand time, inverted reference filtering and reversed extraction
  order failed their respective checks. The harness uses bounded
  lists, a linear dictionary, one member per archive and sequential
  callbacks. It excludes concurrent parsing, competing providers,
  DSOs and scripts. Native probes exercised 36 scenarios. All 360
  normalized optimized function bodies matched after extraction.

  Rechecked four changed paths after `1393a09bd8`. PUB8 passed 3/3
  and 2/2 covers for ordered windows and disjoint deletions. INIT15
  passed 2/2 on the optional fragment-map reference. PE7 passed 1/1
  for equal section and ordinal counts. MAC5 passed 5/5 with the
  ordinary mapped overlay. All five original mutations failed at
  their recorded assertions. The new malformed-input guards and
  LINKEDIT mode are outside these bounded reruns.

- Rechecked on `5152d802bf` with Kani 0.68.0 after upstream changes.
  RES3 passed 4/4 covers with the typed group ring. A self-link
  failed the closed-set comparison. MAC2 passed 2/2 covers with
  the added committed-length check. Incorrect termination and short
  publication still failed the byte and length checks. The PUB1
  restoration proof passed 2/2 covers with the wrapped originals.
  PUB2's two successive repairs passed 4/4 covers after the delta
  arithmetic changed. Using the old row twice and dropping the queued
  write still failed the change and queue-length checks.

- Based on `ae2f2ce1bf`, Kani 0.68.0. MAC5 passed 5/5 covers.
  Two mapped four-byte pages start with arbitrary bytes. Dirty both,
  then overwrite across the seam with arbitrary bytes or the original
  backing bytes. Reject a final overrun. For each prefix and every
  byte the full read result matched serial writes. Skipping writes to
  dirty pages that match the backing and copying the wrong partial
  slice both failed this check. The harness retains Cow page storage,
  uses a dense two-entry map and checks read extensions in an eight-byte
  array. File I/O, borrowed whole pages and drops are outside the proof.
  Six Linux unit tests passed. All 107 normalized optimized function
  bodies matched before and after extraction.

- Based on `c2bd22d132`, Kani 0.68.0. LAY6 passed 8/8 covers.
  For GNU and LLD compare eight selectors against four sources (a,
  a(a), a(b), b(a)) with explicit masks. Check ordinary matches, a
  scoped exclusion after a guaranteed miss, an unaffected section
  and an unbound registration. Inverting GNU archive eligibility and
  confusing LLD selector kinds failed the exclusion and selection
  checks respectively. The proof uses parsed shapes, split names and
  fixed literal and prefix predicates. The native matrix exercises
  parsing and binding. Nested scopes and general paths and globs
  remain outside this proof.

- Based on `95ba1e7e51`, Kani 0.68.0. INIT7 passed 2/2 covers.
  Two arbitrary 64-bit hashes populate tables of lengths 2, 0 and
  1 with a collision across the gap. The proof checks every hash,
  table and ordinal before sorting, including all-zero and equal
  low-half hashes. It uses real spare storage and OnceCell, inline
  work lists and three indexed callbacks. Swapping owner and ordinal
  failed the row check. Publishing one row too few failed the length
  check at sort entry. Sorting and lookup are outside this proof.

- Based on `95ba1e7e51`, Kani 0.68.0. INIT8 passed 2/2 covers.
  Six distinct rows form three shares. Four independent deletions and
  two competing weak definitions exercise either winner and an empty
  middle share. The proof compares every published row with serial
  retention, checks spare capacity and uses real disjoint destination
  slices. The retention callback models the old-image policy. It feeds
  decisions from `definition::locate` to the compactor, while rewrite
  uses that lookup for additions. This proves compaction given those
  decisions and excludes old-image classification and later additions.
  Reversing rows within a share or handing the writer shares
  in reverse order failed the identity check. The harness uses inline
  scratch lists, symbolic lookup, reduced rows and share width two.
  A native test exercises both winners with three 8192-row shares.
  The optimized code retained identical instruction bodies.

  INIT23 also passed both checks again after the relocation scan
  changes in `819c3659c2` (2/2 covers each). Both initialization and
  caller mutations still failed their recorded checks.

- Based on `95ba1e7e51`, Kani 0.68.0. DRV1 passed 4/4, 5/5
  and 4/4 covers. Two modules independently choose their symbol
  order, encoding, flags and resolution bytes. Check every bit against
  a per-file table. Exercise zero to three modules and ordered entries,
  an absent required name, a near miss and a discarded name with and
  without a mapping. Mutations clearing the wrong bit, swapping
  positions, accepting an extra entry and changing the default all
  failed the corresponding checks. The proof uses checked two-entry
  storage, byte lookup and prefix models and omits error text. Native
  tests exercise the library maps and diagnostics.

- Based on `2b2a1247a0`, Kani 0.68.0. INIT6 passed 2/2 covers
  for planning and 2/2 for publication. Two parsed sections share a
  CIE, with a 16–271 byte first FDE and a valid or missing final
  owner. The planner matched every field of the serial plan, including
  the filtered CIE. Given that plan the writer matched every fragment,
  owner, byte offset and final size. It published only on success.
  Zeroing section starts failed the offset check. Ignoring a writer
  error reached the publication guard. The harness models one-key
  lookup, scratch lists, diagnostics, Arc and indexed scheduling.
  Native tests cover the real workers. Raw parsing and larger batches
  are outside this proof.

- Based on `2b2a1247a0`, Kani 0.68.0. INIT2 reached 3/3 covers.
  Three runs contain zero to two distinct tokens each and at least
  one run is empty. Start with one arbitrary byte in six slots and
  check the published length, prefix, concatenated tokens and every
  unused spare byte. Threshold one forces parallel planning whenever
  any run is nonempty. The scheduler uses inline job storage and
  either completion order with real Vec reserve and publication.
  Starting at zero failed the length check. Pairing every job with
  the first run failed the token comparison. A native two-worker
  test covers capacity growth and explicit pool selection.

- Based on `2b2a1247a0`, Kani 0.68.0. PDB4 reran after the prefetch
  change in `6060d0b678`. Both owner checks passed, with 1/1 and 2/2
  covers. The production iterator collects into three checked positions
  per shard. The slot model retains owner bytes for collision checks,
  and prefetching is a no-op in the harness. Comparing only the first
  byte instead of the complete name failed the owner check. Native
  tests passed with the actual slot table and prefetch walk.

- Based on `fce0800d35`, Kani 0.68.0. INIT5 and PDB3 each reached
  both covers. INIT5 checks all six completion orders of three retained
  lists with an empty middle list. Both outer lists contain base and
  versioned names. Use arbitrary u32 owners, distinct version offsets
  and inline job storage. Verify key slice identity, lengths and symbol
  association through real output publication. Changing one symbol bit
  broke that association.
  PDB3 decodes the header, counts, offsets, unique names, terminators
  and padding for three modules, the middle one empty. Vary the split
  of three references and which ASCII name repeats. The checked buffer
  holds 36 bytes. A byte-wise ownership model with colliding hashes
  supplies first owners. Counting one source for the empty module
  failed the independent count check.

- Based on `2954e61873`, Kani 0.68.0. WAS2 passed with 3/3 covers
  without imports and 2/2 with an aliased import. Run layout on the
  symbol, import and type lists of two code-free objects, varying
  legacy pinning and zero to two definitions. For every reference
  check presence, assigned index and original table identity. Moving
  the shift threshold or assigning the reserved symbol to zero failed
  the slot check. The proof uses checked direct maps and three output
  slots, and compares up to 25 bytes for the ABI name. Native tests
  exercise all 12 layouts with real containers. Import renaming, code
  scanning, diagnostic formatting and malformed inputs are excluded.

- Based on `17d703f8ce`, Kani 0.68.0. INIT21 passed 5/5 covers with
  two objects and two eligible sections containing a relocation each.
  The second object is either empty or contributes one candidate. Check
  five exclusion causes, fresh and prewarmed single-key storage, global
  indices, owner and target ranges, and unique initialization. Replacing
  a global ID with a local index failed the second object's ID check.
  The fixture uses projected object, cache and partition inputs, checked
  buffers and serial indexed workers.

- Based on `17d703f8ce`, Kani 0.68.0. MAC4 reached 6/6 covers for
  every zero- to two-byte query on a terminal prefix with two children.
  Vary sibling order, each one- or two-byte offset encoding and each
  pointer to either a valid node or the end of input. Compare with the
  explicit bindings, distinguishing an absent key from a bad traversed
  offset while permitting unused broken children. Ignoring the edge
  label returned the wrong result. Other trie shapes are excluded.

- Based on `b9b5e9ea69`, Kani 0.68.0. WAS5 passed 4/4 covers. From a
  nonzero cursor, compare i33 decoding of zero to six arbitrary bytes
  against an independent signed sum of at most five payload groups.
  Check exact consumption on success, truncation and continuation past
  the fifth byte. Excluding the largest unsigned index broke the value
  check. Diagnostic formatting and backtraces are outside the claim.

- Based on `00e1102aaa`, Kani 0.68.0. PE6 passed 3/3 covers. Fold four
  ordered nonempty intervals with 16-bit starts, lengths one to 256,
  two owners, two outputs and independent fixed flags. Check every cut
  and emitted run against maximal chains, including gaps of 64 and 65
  bytes after a nested interval. Replacing the running maximum with the
  latest end broke both the cut and length checks. The proof supplies
  ordered inputs and uses checked storage for each owner's result.

- Based on `00e1102aaa`, Kani 0.68.0. INIT24 passed both covers.
  Two shards have one or two globals each, with an empty shard between
  them. Vary keyed prefixes and visit order, including a repeated
  occurrence. Compare all six slot writes with serial numbering and
  check every global before exclusion policy. Omitting the shard base
  failed the second shard's mapping. Uses supplied local numbering,
  projected global name and visit fields and serial worker execution.
  Policy decisions and worker synchronization are excluded.

- Based on `d9de7fe2fa`, Kani 0.68.0. PUB2 passed 6/6 covers for
  either phase of two edits. One ordinary member has one pending route
  and one x86-64 ET_EXEC absolute field at offset zero. Vary two u64
  bindings and i64 addends. After each accepted step, check the queued
  section write or equal-value omission, the reconstructed field against
  fresh arithmetic, both retained bindings and the cleared pending list.
  A missing third binding, wrong blob or unfixed graph must leave the
  change pending with no writes. The old-row and missing-consumption
  mutations failed acceptance. The fixture supplies parsed headers and
  cache lookups, checked single-entry storage and bounded slice equality.
  The empty reference merge requires both lists empty. Excludes loader
  writes, competing patches, archives, landing pads and threading.

- Based on `b911bdab36`, Kani 0.68.0. PDB4 passed both covers.
  Two distinct names collide, a third uses another shard and a late
  byte copy duplicates either colliding name. Check equality directly,
  then verify all four first owners and individual stores for both
  two-plus-two and three-plus-one partitions and both worker orders.
  Comparing just the first byte merged distinct names. A native check
  confirmed the owners when the verifier miscompared subslices of one
  backing array. This proof uses separate strings, supplied buckets and
  a linear collision table. Scheduling and bucket construction are
  excluded.


- Based on `c864f969c3`, Kani 0.68.0. INIT26 passed both 2/2 cover
  sets. After a one-name prefix, process two two-symbol sources together
  or in successive calls. Compare every position, byte, kind and part
  range with eager insertion order after filtering a weak or strong
  lazy undefined symbol. Checked fixed storage rejects double writes
  and holes. Freezing the part cursor broke the last range. Omitting
  the prefix from the published length failed on the first append.
  Uses ready symbols without metadata, serial workers and a three-part
  sorting network with the production key. Native one- and four-worker
  tests compare deferred archive batches with eager collection.

- Based on `761ae2b37c`, Kani 0.68.0. PDB2 and INIT18 passed with
  7/7 and 4/4 covers. PDB2 varies seven page numbers on ten 64-byte
  pages. Compare the map, two directory pages and two two-page streams
  with a pairwise distinctness and range check. Ignoring repeated
  claims above the reserved pages admitted invalid ownership. Header
  words are supplied at checked offsets. A second free-map period and
  parsing are outside the model. INIT18 scales the parallel thresholds
  to two disjoint groups of two-byte pages. Check a five-byte stream
  with two spare bytes, an optional gap, mapped and file-backed copies,
  exact file reads and complete-page notes. Reading the first page in
  place of the correct run start broke the output byte comparison.
  The jobs run sequentially. The scalar path is excluded.

- Based on `444e26156e`, Kani 0.68.0. PUB7 passed with 3/3 covers.
  The PE graph cache and its proof have since been retired.
  Two indexed updates share four distinct permuted IDs. Remove the
  incoming edge to a two-node cycle, then add a root pointing into it.
  Either cycle member may independently be a root. Check IDs, edges,
  roots and reuse count, comparing all live bits with three rounds of
  fresh propagation after each edit. Expanding only current edges in
  place of removed ones failed the first comparison. Checked inline
  storage bounds each node to one outgoing edge and work lists to six
  entries. The index order stays fixed.

- Based on `564e3069cd`, Kani 0.68.0. DRV2 and RES8 passed with 3/3
  and 4/4 covers. DRV2 checks both masks against four linear grammars
  over five overlapping options, ASCII arguments of length zero to six
  and both case modes. Removing exact-name priority failed the short
  mask check. Trie generation is outside this proof.
  RES8 uses one shard and a linear table with every hash equal. Two
  ordered lists share a name. Compare all three owners with list order,
  including both numeric ID orders, and check an equal-length miss and
  an overlong miss. Matching by length alone failed the lookup oracle.
  Parsing, hash table internals and worker scheduling are excluded.

- Based on `a9cf263b16`, Kani 0.68.0. INIT3 and INIT4 each passed
  3/3 covers. INIT3 counts four ascending tokens split evenly across
  the high bit, then varies placement within the allocation. Matching
  totals require exact bucket order. A weakened cursor check published
  a mismatched histogram. Overfilling the last bucket panics before
  that guard and is excluded. INIT4 varies all 16 two-bucket choices,
  all three internal cuts and forward or reverse completion with an
  empty middle run. Checked plan storage and a serial worker model
  drive the production scatter and raw writes. Check all boundaries,
  stable ranks and final length. Publishing one fewer item failed.

- Based on `a9cf263b16`, Kani 0.68.0. RES7 reached all three covers
  for four vertices, two unwind dependencies and one ordinary edge.
  Up to vertex relabeling the graph and roots vary freely. A one-bit
  queue drains the ordinary edge after each production expansion.
  Compare each pass's change flag and newly expanded targets with the
  live set difference, then check the final set against simultaneous
  edge relaxation. Tying progress to the returned work list missed a
  newly marked target and failed the change assertion.

- Based on `a9cf263b16`, Kani 0.68.0. PUB8 passed all three covers.
  On eight bytes, vary two nonempty separated windows and zero to two
  sorted disjoint deletions. With room for three gaps, check rejection
  at window boundaries, exact gap extents and destination rank from
  deleted prefix lengths. Replacing cumulative deletion length with
  the last deletion length failed the byte rank assertion.

- Based on `a9cf263b16`, Kani 0.68.0. INIT11 and INIT12 passed, both
  with 2/2 covers. INIT11 dispatches two representatives and an alias in
  descending shard order through the long table (four initial slots).
  Equal bytes and a primary hash collision with distinct secondary hashes
  exercise ownership, offsets and original fragment order. Reusing the first
  shard offset left an unwritten sentinel. INIT12 scans one-byte fragments
  across three groups with an empty middle group. Recorded writers distinguish
  identical result words. Dropping the group base caused a duplicate write.
  This model uses two shards, checked fixed storage, one distinct byte per
  shard and no coalescing. Native tests exercise both write modes with one
  and four workers. Neither proof models concurrent scheduling.

- Based on `0506be879c`, Kani 0.68.0. INIT17 checks the caller
  with two chunks of two records or a one-record tail, including the
  sorted bypass. Every output is a permutation with increasing original
  indices within each category. Checked writes enforce disjointness and
  completeness before conversion. Flat byte buffers avoid a CBMC model
  of nested array copies that preserved stale destination bytes. A native
  cross-check passed all category sequences at both sizes.
  Replacing increments with presence bits fails on four records. That
  edit is equivalent for three records here. Only the first chunk can
  repeat a category. The final record then sorts either after the pair
  (the bypass) or before it (the pair's count does not affect any
  occupied start). Ignoring a partial chunk's count fails on three.

- Based on `0506be879c`, Kani 0.68.0. INIT14 checks both radix
  representations separately. Four increasing fragment starts span
  five two-byte buckets. Workers split them 4+1 or 2+2+1 and the last
  block is partial. Checked storage enforces publication and unique
  writes. A symbolic bucket is compared with a linear count. Rejecting
  equality in the walk fails both checks. Scheduling is sequential.
  WAS6 compares one allocation with a wide sum for arbitrary 64-bit size
  and cursor and powers through 63. It distinguishes size, alignment and
  addition overflow. Rejecting the largest valid size fails.

- Based on `6d7772ccb7`, Kani 0.68.0. MEM5 checks a fixed
  4/8/4-byte record stream. With a valid origin, every second hint is
  checked with real framing and both worker orders. Extending the first
  block through the payload fails the admission oracle. A separate
  check varies both hints with a malformed origin and requires rejection
  before assigning any nonempty block. Removing the origin gate fails
  this check. Output slots are poisoned and checked before publication.
  Temporary pairs are bounded and scheduling is sequential.

- Based on `6d7772ccb7`, Kani 0.68.0. WAS1 compares the span
  selector to a linear search on four ordered disjoint intervals. The
  caller uses 32 or 33 non-code sections, a fixed-stride oracle with
  a varying boundary and an arbitrary 64-bit query. An inclusive end
  and withholding the last section both fail. Code bodies are external.

- Based on `6d7772ccb7`, Kani 0.68.0. INIT19 checks the real
  iterator and two scaled chunks of three records (8, 12 and 16 bytes)
  in either order. It checks framing, PCH diversion, leaf failure, output
  slots and reference rebasing. Using chunk length as the reference base
  fails. Leaf parsing and scheduling are modeled.
  MEM7 checks both wire orders and every cut of a 62-byte archive index.
  Five rows share offset zero, the last offset and all six table bytes
  vary. A reverse scan checks every returned span. The bounded parser
  uses scalar byte search. The NUL index builder is checked separately.
  Changing the inclusive lookup or losing the base of a later terminator
  fails. Native tests exercise fallback between byte orders.

- Based on `6d7772ccb7`, Kani 0.68.0. MEM4 drives two explicit
  addend records through the compact and full decoders at every input
  cut. Two-slot storage retains the real spare-slot writes and tracks
  publication. All flags and scales, four- and eleven-bit deltas and
  one-byte signed fields are included. Returning success on fallback
  fails. Allocation growth and diagnostic formatting are excluded.
  PE5 compares i386 wrapping and AMD64 absolute range decisions with
  wide arithmetic, including weak targets and cancelling addends.
  Removing the first ADDR32NB check fails. Diagnostics are abstracted.

- Based on `ca64daa106`, Kani 0.68.0. After the routing change
  in `0d301371cf`, PE2 requires a direct branch exactly when the target
  is reachable. The other site can still need the shared thunk. All five
  witnesses passed, including the negative limit and positive overflow.
  Requiring an unnecessary thunk, losing the addend and withholding the
  required write each fail independently.

- Based on `ca64daa106`, Kani 0.68.0. INIT22 checks two PE
  nodes with three local references, either split, singleton or shared
  classes and both completion orders. Checked slots track exact target
  values and disjoint writes before publication. Omitting the node's
  starting index causes a duplicate write. Redirect resolution, final
  folding and thread scheduling are external.

- Based on `ca64daa106`, Kani 0.68.0. LAY4 checks full-width
  addition and subtraction against a base table for numbers, the location
  counter and two fixed sections under GNU and LLD rules. Reversing the
  DATA guard changes a diagnostic. The fixture checks wrapped values,
  section bases and diagnostic bytes, excluding unrelated operators.
  DRV4 checks every prefix of an expression and a continued ULEB in
  either order followed by a four- or eight-byte set-location operand.
  Emitting one byte early fails the offset check. Native tests exercise
  how the collector discards fields on errors.

- Based on `ae065b5844`, Kani 0.68.0. INIT27 takes four calls
  in two files through the real filter and bin constructor. Each call
  independently chooses its output and retention. The two outputs are
  ranked in reverse with one bin each. Checked writes and serial counts
  detect a wrong second-file index base. Storage is bounded and workers
  are sequential. Native tests exercise one and four workers.
  ELF7 checks every nonempty query over three MiB and three sorted
  sites against a linear filter by overlapping one-MiB bins. Including
  the upper endpoint fails at a boundary.

- Based on `ae065b5844`, Kani 0.68.0. INIT13 checks two runs
  of two names with a one-byte prefix, an empty name and a repeated
  name. A missing run stride causes a duplicate hash write. A separate
  proof checks the real raw copy and zero terminator at every fitting
  offset in five bytes for names up to two bytes. A wrong NUL store fails.
  INIT20 permutes three parse outcomes, including a server in any
  position, and tracks writes before conversion. Aliasing worker slots
  and misclassifying a server failure break distinct checks. Parsing and
  scheduling are external.
  INIT28 checks two short export-list runs. Letter and digit choices
  exercise acceptance, failed workers, cleanup and a missing delimiter.
  Not consuming a delimiter changes acceptance. Text ownership is modeled
  by spans. PUB5 now also exercises the actual reader's span check on
  up to 32 bytes, arbitrary offsets and lengths and alignments 1, 4 and
  8. Capping alignment at four fails. Mapping and casts are external.

- Based on `024e5cae6c`, Kani 0.68.0. INIT15 exercises ordinary
  and prepared caches with two local symbols, both start orders, repeated
  lookups and a slot collision. Distinct affine maps stand in for fragment
  lookup. Skipping reinstallation on a section switch gives the wrong
  value. INIT25 uses three materialized parts, a skipped middle part and
  a repeated one-byte name. Reverse completion and checked slots preserve
  ordered keys and entries. Publishing a name as an object fails. Object
  parsing and synchronization are outside these checks.
  RES6 compares the real GNU chain lookup to a linear choice for up to
  three entries with colliding hashes, hidden definitions and weak or
  strong candidates. Reversing the binding test fails. The bloom filter
  admits all candidates. Explicit version queries are outside the fixture.

- Based on `26e20a9a9b`, Kani 0.68.0. INIT10 drives four globals
  in two runs through collection, including swept and absent symbols,
  errors and successful results. Sequential workers use a checked
  occupancy mask around the real writes before conversion. Omitting a
  discarded slot fails even on error. Native tests use 2,048 records.
  PE2 now starts with two independent arbitrary buffers and checks the
  entire non-writer buffer. Dropping the reachable site's required write
  corrupts the decoded destination. PE3 rejects emitting a target RVA
  instead of the site RVA. Both also retain the original route checks.

- Based on `3ac3961d52`, Kani 0.68.0. ELF4 checks the descriptor
  against an independent wide decoder for arbitrary 64-bit addresses,
  sizes and aligned previous endpoints, including failure preservation
  and both nine-byte fields. ELF5 checks a four-entry restart after eight
  encoded bytes, including a repeated entry, reordering, inconsistent
  sizes and partial overlap. The fixture uses a sorting network and
  checked preallocated storage. Off-by-one granule counts and a stale
  restart cursor both fail. Allocator growth and library sort are external.

- Based on `41417eda97`, Kani 0.68.0. DRV5 covers every cut of a six-byte DWARF32 record payload followed
  by a DWARF64 header, up to two payload bytes and a zero terminator
  in either byte order. Checks arbitrary IDs, extended lengths including
  unrepresentable ends, the second offset and termination after errors.
  Setting the absolute cursor to a record length fails on the second record.
  PE4 supplies a single data section with a 1–256 byte raw prefix, a
  256-byte virtual tail, power-of-two alignments up to 32 and a fixed
  minimum reserve. The actual translation must preserve raw positions
  and apply the same aligned shift to the extent, COMMON and alias.
  Moving the alias threshold by one fails. Excludes reserve sizing,
  interactions between output sections and scheduling.

- Based on `9f12c18424`, Kani 0.68.0. PUB6 saves a map, optionally replaces it, then loads and replays only
  admitted bytes. Independent 20-byte image digests, u64 manifests,
  four-byte maps and a corrupt-seal choice check both acceptance and the
  exact bytes at the sink. Removing the manifest gate admits a stale map.
  Models storage, digest derivation, seal primitive and transaction I/O.
  Native rollback tests passed. LAY5 compares the GNU scanner's value and
  token extent with explicit expectations for 13 four-byte forms and
  every decimal digit, including suffix competition, units and dollar
  symbols. Selecting the shortest suffix fails. Longer strings are excluded.

- Based on `b1c21655d9`, Kani 0.68.0. RES2 compares the losing COMDAT mask and dropped bytes with a set of
  section IDs. Two files compete for one signature. Two losing members
  and an external section exercise linked and previously dropped cases,
  with symbolic copied flags, known totals and 16-bit sizes. Removing
  the existing-mask guard double counts bytes. Uses a one-slot dictionary
  and serial processing. Excludes linkonce and archive ordering.
  INIT9 models the syscall writing exactly its returned prefix. Exercise
  zero to three requested bytes and up to three short reads, interruptions,
  EOFs or failures through the Unix loop. Replacing accumulated length
  with the latest count fails at the next read. OS behavior remains native.
  PE3 uses three reservations in a different order from their RVAs,
  arbitrary site queries and initial bytes. Check the narrowing decision,
  guarded stores and HIGHLOW records. A search by output offset instead
  of input ordinal fails membership. Excludes planning and diagnostics.

- Based on `a32ca88d5b`, Kani 0.68.0. PUB3 checks every cut of the second of two tagged 16-byte indexes,
  plus a damaged final seal. The actual decoder is checked against the
  summary used in an inductive step of eight candidate positions. Each
  window either returns the same index as a backward byte scan or strictly
  shortens the prefix without changing that answer. The seam and seal
  mutations both fail. In-memory reads and a modeled checksum exclude disk
  durability and cryptographic properties. The native interruption tests passed.
  MAC3 supplies two reserved branches with either order of writer and
  consumer, an aligned u32 destination, and arbitrary initial bytes. Check
  the writer's direct route, decode the peer's short or long thunk, and
  observe stores separately. Suppressing the near writer and misrouting
  the far branch both fail. Excludes island planning and scheduling.

- Based on `352714ea47`, Kani 0.68.0. ELF2 compares authenticated RELR decoding with three sorted even
  u64 sites, including duplicates and changes of residue after a bitmap.
  It checks reserved capacity and assumes sorted input. Removing the stride
  check changes bitmap membership. LAY1 checks every interval against the
  surviving bytes after two disjoint representable deletions, excluding
  malformed tables and the streaming cursor. LAY3 checks two advancing
  placements, a possible shrink and deferred region checks against wide
  endpoints under GNU and LLD rules. Excludes cursor overflow, overlays
  and diagnostic text. Both layout mutations fail at the boundary.
  MAC2 checks all six orders of three contiguous appends of 0–2 bytes to
  a two-byte prefix. It checks initialized slots before publication. Both
  the incorrect terminator and the short published length fail. Allocation
  and thread scheduling remain outside this bounded check.

- Based on `352714ea47`, Kani 0.68.0. PUB5 checks every truncation of a two-record fixture, arbitrary native
  indices against wide wire offsets, every field in either symbolic record
  and the region accessor on 32 bytes. The stride, field-source and path
  mutations fail independently. Excludes backing I/O.
  PE2 supplies a coherent reservation for two aligned sites within 16-bit
  reach of the thunk. Widths vary independently over 16, 21 and 28 bits. Either
  may own the thunk, even when the writer reaches the target directly.
  Check both signed routes and decode the emitted instructions for aligned
  i32 addends and u32 destinations. Omitting addend compensation changes
  the branch destination. Reservation planning and diagnostics are external.
  ELF6 covers a five-halfword stream in either endian mode and every aligned
  page residue with every byte truncation. Stepping through a
  wide instruction as two halfwords changes the hit list. Target decoding
  is outside this check.

- Based on `7ed225bd0f`, Kani 0.68.0. INIT23 checks every import filter slot on enable and re-enable using distinct
  36-bit keys, then observes the published import demands through a disabled
  call and four enabled calls with two colliding keys. Includes zero and the
  largest global ID. The all-ones empty marker is outside the packed domain.
  Caller checks cover two collision patterns, excluding downstream emission.
  MEM8 checks every tail of 1–7 bytes in buffers up to 16 bytes at two
  alignments, plus the empty suffix through the caller. SIMD remains native.
  The three replay cases catch an incorrect sentinel, overlapping ID and kind
  bits, and the wrong shift for overlapping loads.

- Based on `26c1d14275`, Kani 0.68.0. ELF3 decodes the branch, JAL and compressed
  fields using independent ISA bit maps and checks untouched bits. RES3
  compares the production ring to group membership over four sections,
  including permutations and outsiders. The input groups are disjoint.
  A misplaced branch bit and a self-loop each failed their semantic checks.

- MEM6 passed with Kani 0.68.0 in `7340baae57`.
  Both readers start one byte into a buffer with 0–11 bytes remaining.
  The short reader starts after a failed single-byte check. Its fallback
  records the handoff cursor. The fallback implementation is caller-specific.

- PUB1 and MEM3 passed with Kani 0.68.0 in `ea55ad57cf`.
  The repair oracle uses two adjacent destination ranges in a 24-byte
  image. It checks admission and retained fields, leaving equal-start
  ordering unspecified when overlaps are permitted. Section discovery and
  diagnostics are outside the proof. The relocation proof uses three
  one-row tables with distinct offsets and an arbitrary replacement.
  It checks the production vacancy test, prefix conversion and lookup.
  Native parser tests cover arena storage and duplicate lazy tables.

- The PUB2 component checks and PDB1 passed with Kani 0.68.0 in `ffa1ec1231`.
  PUB2 separately checks the change detector, binding resolution, whole-field
  repair and pending-plan refusal checks for fixed x86-64 absolute fields.
  The repair uses two known symbols and one missing binding. The
  [native sequence](../crates/bald-fast-relink-commit/tests/fixed_layout/sequence.rs)
  compares both persisted files after acceptance, refusal and retry.
  Dynamic loader metadata and overlapping fields are outside this claim.
  PDB1 observes a symbolic ordinal in the actual dispatch for 16 and 17
  pages. Native page tests exercise the vector sink and MSF readback.
  The allocator and its caller retained the same optimized instruction
  sequences in a local x86-64 benchmark.

- PUB4, INIT1, MEM1, MEM2 and LAY2 passed with Kani 0.68.0 in
  `8d04ec1325`. The cache proof observes writes before
  `set_len` and checks the shard loop separately with a linear table
  and two colliding keys. The four-row bound permits at most three
  replacements. Native tests use the real hash table and thread scopes.
  The writer proofs check disjoint slices or track destinations, with
  serial execution of worker bodies. INIT1 has two parts with three
  ordinals and totals 65–128. MEM1 includes empty parts and a native
  drop-count test. MEM2 uses distinct symbol and origin tokens. LAY2
  checks the fine pass on the group containing an arbitrary final rank.
  These checks exclude scheduling, thread panics and allocator failure.

- ELF1 passed with Kani 0.68.0 in `f6abb42705`.
  The ELF32 loader oracle uses three sorted, distinct, word-aligned
  addresses with at least one adjacent distance of 31 words or less.
  It checks the sort precondition and decodes each emitted set bit.
  Three isolated base entries and the library sort are outside this run.

- RES4, MAC1 and WAS4 passed with Kani 0.68.0 in
  `a99152605c`. RES4 checks two candidates and inline absolute, global
  and LSDA targets. Either wide-pool access fails the check. A separate
  family of 256 pairs has equal seeds and distinct absolute identities.
  MAC1 checks each of eight suffix bytes after a two-byte prefix. Sorted
  starts are 0–15, lengths 0–2 and file bases 0–3. The planner cannot
  access the image. A native test exercises refusal, retry and a piece
  crossing the 1 MiB worker boundary. WAS4 uses a three-entry insertion
  log with a linear predecessor lookup. The real tree is exercised by
  native tests. The optimized x86-64 benchmark executables for both
  production refactors retained byte-identical text sections.

- INIT16, RES1 and PE1 passed with Kani 0.68.0 on the change based on
  `a99152605c`. INIT16 checks the dense path after filtering and range
  validation. Two files in one chunk contribute zero or one byte per
  input section. The section proof checks all count pairs up to four
  total jobs. It models the library sort with a compare and swap on at
  most two different output offsets. The scatter proof uses the proven
  bases and visits files in reverse. The sparse path is outside this run.
  RES1 uses three files with two ordinary definitions each, two active
  shards and three names. It compares emitted occurrences and calls
  production selection for an arbitrary name after routing. It excludes
  archive keys, wrapping and table numbering. A native test runs both
  resolution phases with a real route collision and duplicate definition.
  PE1 checks the general REL32 writer with all six biases, full-width
  RVAs and a signed addend. The wide oracle uses image base 0x140000000.
  Diagnostic construction and disposal are stubbed. Native
  [dispatch tests](../crates/bald-pe-write-reloc/tests/relative_contract.rs)
  check the actual errors and high image base.

## What the inventory measures

The initial scan at `5a16c1fbb6` inspected 1,472 first-party crate
manifests, their Rust sources, build scripts and test trees. It found
207 crates hosting Kani suites,
616 direct proof functions and 15 cases from three proof macros. These
are source counts before target configuration. The audit used function
bodies, proof bounds, tests, caller contracts and existing verification
notes to select properties. This is a risk-based selection. Neither source
presence nor a passing helper proves all behavior of a crate.

The initialization review separately traced calls spelled `.set_len(`,
`.assume_init(` and `.assume_init_mut(` in production functions. It
distinguishes publishing values from resizing files, reading platform
structures, and reserving storage containing `MaybeUninit`. The scan found 98 such call sites. Of these, 45 map to 35 core
properties, 36 resize files, 15 consume OS results and two create storage
whose element type allows uninitialized contents. A bucket scatter into
uninitialized slots is included when the result is later read as values.
This is a defined slice of the ownership problem. Raw pointer casts and macro-generated
code need separate review. The CLI keeps its own
[family and link evidence index](cli-proof-coverage.md). SMT models under
`verification/`, fuzz targets, fixtures and third-party libraries do not add
to the Kani score.

The initial Linux run at `5a16c1fbb6` used Kani 0.68.0 and CBMC 6.11.0.
It passed 16 harnesses and reached 19 coverage goals for the original
14 core properties and OPT6. Later entries under **Verification runs**
record the bounds and revisions for additional claims.

Each sufficient row covers the contract within the bounds in its run
entry. Check that entry for modeled inputs, schedules and exclusions.
A linked harness may establish only one step. The completion fraction
measures progress through the selected properties and cannot estimate
the fraction of all bugs ruled out.

## Publish and replay

| ID | Tier | State | Production code | Kani evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| PUB1 | S | Sufficient | [output-patch-validate::validate_writes](../crates/bald-output-patch-validate/src/lib.rs#L596) | [original_field_matches_eager_restoration](../crates/bald-output-patch-validate/src/proofs.rs#L7) · [disjoint_repairs_agree_with_ownership](../crates/bald-output-patch-validate/src/proofs.rs#L109) · [overlapping_repairs_still_require_valid_fields](../crates/bald-output-patch-validate/src/proofs.rs#L115) | Restoring a field assumes a valid write list. Check the list first. For three repairs, compare admission with byte ownership, including exact duplicates, conflicting overlaps, widths 0–9, end overflow and name versus code destinations. Exercise both overlap policies. |
| PUB2 | S | Sufficient | [output-patch-validate::validate_patch_plan](../crates/bald-output-patch-validate/src/lib.rs#L240) | [a_pending_binding_obligation_refuses_publication](../crates/bald-fast-relink-commit/src/proofs.rs#L102) · [a_validated_window_and_cache_fields_match_a_cold_step](../crates/bald-fast-relink-commit/src/proofs.rs#L114) · [two_repairs_use_the_selected_binding_and_addend](../crates/bald-elf-incr-endbr-scalar/src/proofs.rs#L124) · [changing_either_dependency_emits_a_binding_obligation](../crates/bald-fast-relink-commit/src/proofs.rs#L36) · [production_rows_drive_successive_repairs](../crates/bald-elf-incr-endbr-scalar/src/proofs.rs#L47) · [pending_routes_reach_the_file_before_clearance](../crates/bald-elf-incr-endbr/tests/kani/publication.rs#L387) | A pending change already blocks validation. Follow two successive edits through the production transition. A change to either dependency must be discharged against the new binding before publication. Compare the final fields with fresh evaluation and cover refusal after one valid edit. |
| PUB3 | S | Sufficient | [relink-store::latest_index](../crates/bald-relink-store/src/index.rs#L15) | [torn_append_selects_the_latest_sealed_record](../crates/bald-relink-store/src/proofs.rs#L130) · [every_scan_candidate_matches_the_footer_decoder](../crates/bald-relink-store/src/proofs.rs#L80) | A torn append must never supersede the last complete generation. Use an in-memory reader over two index records, cut every suffix of the second and vary the scan window seam. Check the selected index against a backwards byte scan. Keep real interruption tests for durability. |
| PUB4 | S | Sufficient | [input-cache-index::decoded](../crates/bald-input-cache-index/src/lib.rs#L177) | [both_chunks_initialize_even_skipped_and_invalid_rows](../crates/bald-input-cache-index/src/proofs.rs#L40) · [colliding_paths_keep_the_last_serial_row](../crates/bald-input-cache-index/src/proofs.rs#L100) | Rows decoded in parallel must be initialized before lookup. With two chunks of two rows, track writes separately from the output. Check Skip, Invalid and duplicate keys across chunks against serial insertion. Any invalid row must decline the whole index. |
| PUB5 | S | Sufficient | [input-cache-format::decode_at](../crates/bald-input-cache-format/src/lib.rs#L512) | [cached_churn_identity_belongs_to_the_recorded_strict_command](../crates/bald-input-cache-format/tests/wire_format.rs#L91) · [two_records_require_the_entire_wire_range](../crates/bald-input-cache-format/tests/kani/entries.rs#L10) · [selected_record_matches_every_field](../crates/bald-input-cache-format/tests/kani/entries.rs#L28) · [cache_path_matches_wide_endpoint](../crates/bald-input-cache-format/tests/kani/entries.rs#L67) · [read_spans_require_alignment_and_a_complete_range](../crates/bald-input-cache-format/tests/kani/entries.rs#L89) | Command identity alone cannot establish entry boundaries. Vary the entry number through usize, two records and truncation at every field. Check the selected record and wire offset against wide index arithmetic. Check downstream path bounds separately. |
| PUB6 | A | Sufficient | [relink-artifact::replay](../crates/bald-relink-artifact/src/retained.rs#L50) | [retained_map_requires_both_generation_identities](../crates/bald-relink-artifact/src/proofs.rs#L115) | A saved map belongs to one input generation and output image. Model two generations and change each identity independently. Replay must emit only matching bytes. Exercise rollback after publication with the existing filesystem tests. |
| PUB8 | A | Sufficient | [input-patch-spans::gap_copies](../crates/bald-input-patch-spans/src/gaps.rs#L4) | [exact_gap_destinations](../crates/bald-input-patch-spans/src/proofs.rs#L4) · [variable_gaps_follow_the_rank_of_surviving_bytes](../crates/bald-input-patch-spans/src/proofs.rs#L133) | The existing eight-byte example fixes both windows. Vary two ordered windows, including empty exterior gaps, plus zero to two deletions. Check exact destination rank for every copied byte and reject deletions crossing a protected boundary. |

## Memory ownership and binary input

| ID | Tier | State | Production code | Kani evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| MEM1 | S | Sufficient | [parallel-write::par_flatten](../crates/bald-parallel-write/src/lib.rs#L326) | [three_parts_move_each_token_to_its_serial_position](../crates/bald-parallel-write/src/proofs.rs#L7) | Check the actual split and move schedule for three parts of lengths 0–3. Each input element must move exactly once to its serial offset and every exposed slot must be written. Track ownership with distinct tokens. Check non-Copy drops in a separate Rust test. |
| MEM2 | S | Sufficient | [layout-assign-symbols::compact_global_records](../crates/bald-layout-assign-symbols/src/lib.rs#L61) | [optional_records_preserve_order_and_origin](../crates/bald-layout-assign-symbols/src/proofs.rs#L7) | A missing slot or mismatched origin changes a symbol. Specialize the chunk size to two. With four optional records and a permutation, prove a stable local-first partition, exact local count, unique writes and matching origin identities in both recording modes. |
| MEM3 | S | Sufficient | [input-relocations::install](../crates/bald-input-relocations/src/lib.rs#L100) | [installed_prefix_and_replacement_preserve_section_identity](../crates/bald-input-relocations/tests/proofs/lib.rs#L13) | Track the one-based slot table and initialized prefix for three sections in arbitrary valid order. Only installed sections may read rows, including after replacing one table. Check duplicate rejection at the caller before entering the unchecked prefix conversion. |
| MEM4 | S | Sufficient | [elf-crel::compact_rows](../crates/bald-elf-crel/src/table.rs#L84) | [accumulated_fields_maximum_and_fallback](../crates/bald-elf-crel/src/proofs.rs#L47) · [both_vectors_publish_only_complete_tables](../crates/bald-elf-crel/src/proofs.rs#L149) | Extend field arithmetic to two complete compact rows and every truncated suffix. On success each exposed slot must be initialized exactly once and agree with the full-width decoder. On fallback or error no partially filled compact view may escape. Repeat for the full vector before length publication. |
| MEM5 | S | Sufficient | [pdb-type-index::offsets](../crates/bald-pdb-type-index/src/offsets.rs#L3) | [disjoint_blocks_match_serial_offsets](../crates/bald-pdb-type-index/src/proofs.rs#L4) · [block_hints_partition_actual_records](../crates/bald-pdb-type-index/src/proofs.rs#L87) · [malformed_origin_never_dispatches_record_slots](../crates/bald-pdb-type-index/src/proofs.rs#L132) | Feed three actual record headers (4/8/4 bytes) and two independently perturbed block hints through partition and fill. Every successful offset must equal the serial walk. Require complete initialization before setting length and fallback on inconsistent hints. |
| MEM6 | S | Sufficient | [binary-read::read_uleb128](../crates/bald-binary-read/src/leb128.rs#L44) | [wide_digits_determine_value_error_and_consumption](../crates/bald-binary-read/src/leb128/proofs.rs#L34) · [short_reader_preserves_the_fallback_cursor](../crates/bald-binary-read/src/leb128/proofs.rs#L72) | For signed and unsigned 64-bit decoders split by terminator position through byte ten. Use an i128 or u128 oracle. Check value, error class and exact consumed prefix for padded, truncated and overflowing encodings, including the optimized short reader. |
| MEM7 | A | Sufficient | [input-archive-index::bsd_endian](../crates/bald-input-archive-index/src/insertion/bsd.rs#L1) | [six_ranlib_rows_share_the_indexed_string_table](../crates/bald-input-archive-index/src/insertion/proofs.rs#L76) · [ranlib_nul_index_matches_each_terminator](../crates/bald-input-archive-index/src/insertion/proofs.rs#L57) | For six ranlib entries sharing a short string table compare emitted names in both byte orders with independent NUL scans. Exercise the switch to the NUL index. Include truncated count fields, out-of-range names and missing terminators. Respect the reader's actual fallback policy. |
| MEM8 | A | Sufficient | [input-name::load_partial_word](../crates/bald-input-name/src/lib.rs#L167) | [partial_words_equal_the_zero_padded_suffix](../crates/bald-input-name/tests/kani/tails.rs#L5) | Check every valid short tail against a byte-at-a-time load with the same padding. Probe total buffer lengths on both sides of eight and positions at the slice end. Keep target-specific SIMD checks in native tests. |
| MEM9 | A | Sufficient | [icf-partition::partition_serial](../crates/bald-icf-partition/src/lib.rs#L392) | [collisions_preserve_earliest_class](../crates/bald-icf-partition/src/proofs.rs#L3) | Four keys, forced hash collisions and the earliest equal class. This closes the bounded serial class assignment only. Candidate equality is a separate obligation. |
| MEM10 | A | Sufficient | [ragged-table::with_bounds](../crates/bald-ragged-table/src/dense.rs#L11) | [dense_key_isolation](../crates/bald-ragged-table/src/proofs.rs#L3) | For a three-slot budget, all u64 interval endpoints, one key and an arbitrary probe, check inclusive range acceptance, replacement and removal, including the top address. |

## Resolution and liveness

| ID | Tier | State | Production code | Kani evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| RES1 | S | Sufficient | [resolve-shards::resolve_phase1](../crates/bald-resolve-shards/src/lib.rs#L80) | [ordinary_binding_step](../crates/bald-resolve-binding/src/binding_proofs.rs#L66) · [ordinary_shards_preserve_file_order_and_winner](../crates/bald-resolve-shards/tests/kani/lib.rs#L12) | Single-name ordinary binding does not establish sharded order. For two shards and three files, compare emitted occurrences and the winning definition with a command-order fold. Force a routing collision, a weak-to-strong transition and a duplicate strong definition. |
| RES2 | S | Sufficient | [resolve-comdat::drop_link_order_dependents](../crates/bald-resolve-comdat/src/discard.rs#L123) | [competing_groups_charge_each_copied_section_once](../crates/bald-resolve-comdat/src/proofs.rs#L217) | For two competing groups and a linked section outside the losing group, check the drop mask and byte accounting against a set keyed by section identity. Include a section already dropped so its bytes cannot be counted twice. |
| RES3 | S | Sufficient | [gc-state::group_ring](../crates/bald-gc-state/src/ring.rs#L13) | [reachable_sections_are_exactly_the_least_closed_set](../crates/bald-gc-edges/src/walk.rs#L78) · [generated_ring_visits_just_the_roots_group](../crates/bald-gc-state/src/proofs.rs#L14) | The edge closure proof starts with supplied edges. Construct two disjoint groups over four sections. From each root, following the generated ring must visit precisely its group, leave outsiders alone and terminate on repeated membership. |
| RES4 | S | Sufficient | [icf-refine::targets_equal](../crates/bald-icf-refine/src/lib.rs#L192) | [refinement_uses_semantic_identity](../crates/bald-icf-refine/src/proofs.rs#L41) · [colliding_inline_seeds_still_compare_full_payloads](../crates/bald-icf-refine/src/proofs.rs#L74) · [separate_wide_slots_compare_the_original_values](../crates/bald-icf-refine/src/proofs.rs#L91) | False equality can fold calls to different destinations. Check class and offset equality for candidate targets and compare static or mixed targets with their semantic identities. Include equal hashes with distinct payloads and a refinement that separates two classes. |
| RES5 | S | Sufficient | [resolve-extract-onepass::decide](../crates/bald-resolve-extract-onepass/src/decide.rs#L2) | [definitions_and_roots_reach_the_planner](../crates/bald-resolve-extract-onepass/tests/kani/selection.rs#L120) · [accepted_members_follow_serial_demand](../crates/bald-resolve-extract-onepass/tests/kani/selection.rs#L154) · [materialized_members_only_pass_strong_references](../crates/bald-resolve-extract-onepass/tests/kani/selection.rs#L129) | When the one-pass archive shortcut accepts, selected members and their order must match serial unresolved-demand processing. Bound to two providers and one consumer, varying weak demand, earlier definitions and a later dependency. Allow safe abstention and require a reachable fast path. |
| RES6 | A | Sufficient | [dso-gnu-hash::find_hashed](../crates/bald-dso-gnu-hash/src/lib.rs#L235) | [visible_chain_prefers_first_strong_then_first_weak](../crates/bald-dso-gnu-hash/src/proofs.rs#L9) | A bucket hit must preserve the visible definition choice. Build three symbols with a chain collision, hidden versions and competing weak and strong entries. Compare with a linear lookup respecting chain termination and version visibility. |
| RES7 | A | Sufficient | [gc-unwind::expand_live_dependents](../crates/bald-gc-unwind/src/lib.rs#L129) | [newly_armed_sources_reach_the_least_closed_set](../crates/bald-gc-unwind/src/proofs.rs#L8) | For two unwind dependencies and an ordinary edge, compare repeated expansion to a least fixed point. A newly marked source with no outgoing edge must still request another round. Cover duplicate targets. |
| RES8 | A | Sufficient | [version-script-exact::get](../crates/bald-version-script-exact/src/index.rs#L63) | [exact_collisions_obey_list_precedence](../crates/bald-version-script-exact/src/proofs.rs#L128) | Three indexed spellings, one repeated name and colliding hashes must give the same node as a serial version-script lookup under the selected precedence. Check the longest-name shortcut and a missing name. |
| RES9 | A | Sufficient | [input-dedup::survivors](../crates/bald-input-dedup/src/lib.rs#L49) | [removed_indices_repair_all_boundaries](../crates/bald-input-dedup/src/proofs.rs#L3) | Four units and two sorted removals. Check stable retention and cursor repair for every boundary, including the one-past-end position. |

## Layout, scripts and ELF emission

| ID | Tier | State | Production code | Kani evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| LAY1 | S | Sufficient | [layout-placement::remap_boundary](../crates/bald-layout-placement/src/lib.rs#L300) | [streaming_matches_linear](../crates/bald-layout-placement/tests/stream_proof.rs#L8) · [align_interval_counts_only_surviving_bytes](../crates/bald-layout-placement/tests/kani/boundary.rs#L5) | An ALIGN endpoint inside erased code collapses to the start of the deletion. Compare both ends of any interval against the count of surviving bytes with two disjoint deletions. Check monotonicity and adjacent deletions independently of the streaming cursor. |
| LAY2 | S | Sufficient | [layout-dyn-gnu-order::bucket_order](../crates/bald-layout-dyn-gnu-order/src/lib.rs#L156) | [stable_coarse_cursors](../crates/bald-layout-dyn-gnu-order/src/proofs.rs#L3) · [fine_scatter_is_stable](../crates/bald-layout-dyn-gnu-order/src/proofs.rs#L25) · [both_scatter_passes_preserve_stable_ranks](../crates/bald-layout-dyn-gnu-order/src/proofs.rs#L41) | Existing proofs check cursors and fine order separately. Track the actual coarse scatter through final order on four entries, two runs, two groups and both shifts. Every output slot must have exactly one writer and carry the original index at its stable rank. |
| LAY3 | S | Sufficient | [layout-script-regions::check_spent](../crates/bald-layout-script-regions/src/checks.rs#L86) | [relaxed_placements_use_only_final_extents](../crates/bald-layout-script-regions/src/proofs.rs#L25) | A MEMORY region can overflow before relaxation and fit afterwards. Feed final cursors from two placements through usage accounting and rejection. Compare to wide endpoints, including an exact fit, one byte over and deletion removing a provisional excess. |
| LAY4 | A | Sufficient | [script-expr::binary](../crates/bald-script-expr/src/eval.rs#L222) | [add_sub_bases_and_wrapped_coordinates](../crates/bald-script-expr/tests/kani/binary.rs#L65) | For addition and subtraction across number, location and section-relative operands, check the resulting base, numeric value or diagnostic against a table derived from both dialects. Include different sections, same-section cancellation and one wrap boundary. |
| LAY5 | A | Sufficient | [script-number::scan_for](../crates/bald-script-number/src/lib.rs#L16) | [decimal_scales](../crates/bald-script-number/src/proofs.rs#L25) · [lld_literal_boundaries](../crates/bald-script-number/src/proofs.rs#L6) · [gnu_longest_token_and_value](../crates/bald-script-number/src/proofs.rs#L88) | LLD spellings leave GNU longest-match decisions open. Enumerate short ambiguous prefixes with a radix suffix, dollar symbol continuation and a multiplier. Compare value and exact consumed length with an independent token-choice table. |
| LAY6 | A | Sufficient | [script-file-match::matches_for](../crates/bald-script-file-match/src/matches.rs#L22) | [file_selector_and_scoped_exclusion_masks](../crates/bald-script-file-match/src/proofs.rs#L131) | An archive member, its containing file and a stand-alone file can share a basename. Compare selection with a table of explicit selectors and exclusions in both dialects. Include an unbound registration and a second matching pattern. |
| LAY7 | A | Sufficient | [input-rank::place](../crates/bald-input-rank/src/lib.rs#L67) | [least_monotone_shift](../crates/bald-input-rank/src/proofs.rs#L3) | For three arbitrary u32 rank and last-position pairs, a wider cursor checks minimal shifts, repeated ranks and exhaustion. No claim about arbitrary script length. |
| ELF1 | S | Sufficient | [elf-relr::encode_words](../crates/bald-elf-relr/src/lib.rs#L111) | [two_elf64_places_are_encoded_once_in_loader_order](../crates/bald-elf-relr/tests/loader_proofs.rs#L8) · [adjacent_bitmaps_use_consecutive_63_word_windows](../crates/bald-elf-relr/tests/loader_proofs.rs#L41) · [elf32_loader_recovers_exactly_three_sites](../crates/bald-elf-relr/tests/loader_proofs.rs#L60) | Cover the ELF32 path. Decode three distinct aligned sites with an independent loader walk, spanning bitmap slots 30, 31 and 32 and a forced new base. Check order, width and absence of invented sites. The three-site proofs use checked pushes into three reserved slots, excluding allocator growth. |
| ELF2 | S | Sufficient | [elf-relr::encode_auth](../crates/bald-elf-relr/src/lib.rs#L45) | [authenticated_loader_recovers_unique_sites](../crates/bald-elf-relr/tests/loader_proofs.rs#L115) | Three even addresses with duplicates and unequal residues modulo eight. Decode the stream with eight-byte bitmap steps. The emitted site set must equal the sorted unique input, including a residue change immediately after a bitmap. |
| ELF3 | S | Sufficient | [riscv-encoding::set_branch](../crates/bald-riscv-encoding/src/lib.rs#L93) | [encode_every_reachable_displacement](../crates/bald-riscv-encoding/tests/stub_reach_proof.rs#L39) · [branch_fields_and_reach_match_the_isa](../crates/bald-riscv-encoding/src/proofs.rs#L22) | Stub displacement evidence leaves branch fields open. Decode the production branch, JAL and compressed forms for every representable even displacement. Check opcode and register bits, and compare reach guards with signed limits including adjacent failures. |
| ELF4 | S | Sufficient | [aarch64-memtag::encode_descriptor](../crates/bald-aarch64-memtag/src/lib.rs#L138) | [descriptor_fields_round_trip](../crates/bald-aarch64-memtag/src/proofs.rs#L3) · [all_descriptor_widths_match_wide_endpoints](../crates/bald-aarch64-memtag/src/proofs.rs#L120) | Remove the byte-sized gap and length restriction. Split by ULEB width with aligned u64 cursors. A wide decoder must recover valid ranges and reject impossible ends. Include a multibyte gap, an extended size and a failed update with unchanged cursor. |
| ELF5 | S | Sufficient | [aarch64-memtag::encode_descriptors](../crates/bald-aarch64-memtag/src/lib.rs#L106) | [restart_discards_partial_fast_path](../crates/bald-aarch64-memtag/src/proofs.rs#L66) · [late_restart_with_extended_fields_matches_fresh_bytes](../crates/bald-aarch64-memtag/src/proofs.rs#L173) | The restart harness substitutes a one-byte encoder. Repeat a late restart using actual multibyte descriptors, one duplicate and a distinct overlap. Compare bytes with a fresh sorted stream and reject overlaps. |
| ELF6 | A | Sufficient | [arm-a8::scan](../crates/bald-arm-a8/src/lib.rs#L90) | [only_real_page_edge_branches](../crates/bald-arm-a8/src/proofs.rs#L37) · [page_edge_hits_follow_instruction_boundaries](../crates/bald-arm-a8/src/proofs.rs#L71) | Vary page residue and the width of the preceding instruction. A halfword at a page edge may be the tail of a wide instruction. Compare hits with a width-aware walk for both endian modes and a truncated final halfword. |
| ELF7 | A | Sufficient | [veneer-bins::between](../crates/bald-veneer-bins/src/lib.rs#L208) | [between_returns_every_overlapping_bin](../crates/bald-veneer-bins/src/proofs.rs#L196) | With two bin boundaries and three calls, compare with a linear filter on overlapping bins for nonempty queries. Include equal offsets and the upper boundary. Allow extra calls from the boundary bins but never omit a call inside the requested interval. |
| ELF8 | A | Sufficient | [aarch64-auth-relr::next_hints](../crates/bald-aarch64-auth-relr/src/lib.rs#L26) | [partition_and_reservation_converge_or_fall_back](../crates/bald-aarch64-auth-relr/src/proofs.rs#L2) | Two successive arbitrary-width reservation decisions. Shrinking the packed count forces permanent fallback and zero reservation. Check exact settlement and a rebound. |
| ELF9 | A | Sufficient | [elf-loongarch::merge_eflags](../crates/bald-elf-loongarch/src/lib.rs#L159) | [flags_require_consensus](../crates/bald-elf-loongarch/src/proofs.rs#L18) | For three arbitrary words in both orders check unknown bits and pairwise ABI agreement. Valid inputs preserve the union of version and modifier bits. |
| ELF10 | A | Sufficient | [arm-a8::encode](../crates/bald-arm-a8/src/lib.rs#L136) | [thumb_branch_roundtrip](../crates/bald-arm-a8/src/proofs.rs#L3) | Round trip the selected Thumb branch forms for legal conditions and aligned addresses in both byte orders. Require exact signed reach including the BLX PC rule. |

## PE, COFF and PDB

| ID | Tier | State | Production code | Kani evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| PE1 | S | Sufficient | [pe-write-reloc::write_relative32](../crates/bald-pe-write-reloc/src/lib.rs#L70) | [relative_write_is_exact_or_unchanged](../crates/bald-pe-gnu-reach/src/proofs.rs#L3) · [ordinary_amd64_rel32_writes_only_representable_displacements](../crates/bald-pe-write-reloc/tests/kani/lib.rs#L116) | The GNU fast path checks a small image. Compare the general writer to the widened displacement oracle on ordinary AMD64 inputs for all six biases. Cover a high image base, signed endpoints and refusal outside the writer's documented domain. |
| PE2 | S | Sufficient | [pe-range-thunks::route](../crates/bald-pe-range-thunks/src/route.rs#L4) | [margin_covers_every_aligned_drift](../crates/bald-pe-range-thunks/src/known/proofs.rs#L2) · [two_reserved_sites_have_one_writer_and_one_destination](../crates/bald-pe-range-thunks/src/proofs.rs#L47) | Two sites share one reserved thunk. Check who initializes its bytes when the designated writer itself reaches the target. Decode both routes and require a unique thunk writer and reachable destinations. |
| PE3 | S | Sufficient | [pe-pseudo-reloc::apply_narrow_address](../crates/bald-pe-pseudo-reloc/src/lib.rs#L283) | [only_reserved_ordinals_authorize_wrapping_fields](../crates/bald-pe-pseudo-reloc/src/proofs.rs#L16) | Only a reserved runtime entry can authorize narrowing. Use three input ordinals in an order different from RVA order. Check exact site membership, affected bytes and emitted relocation records against a linear lookup, including a miss. |
| PE4 | S | Sufficient | [pe-incr-reserve::reserve](../crates/bald-pe-incr-reserve/src/lib.rs#L39) | [aligned_tail_translation](../crates/bald-pe-incr-reserve/src/proofs.rs#L2) · [all_consumers_receive_one_aligned_shift](../crates/bald-pe-incr-reserve/src/proofs.rs#L75) | The shift helpers leave alias propagation open. Model one raw prefix, a virtual tail, a COMMON and an alias. Verify section extent, unchanged raw positions and consistent aligned movement at every consumer of the shift. |
| PE5 | A | Sufficient | [pe-gnu-reach::truncated](../crates/bald-pe-gnu-reach/src/lib.rs#L70) | [relative_write_is_exact_or_unchanged](../crates/bald-pe-gnu-reach/src/proofs.rs#L3) · [disp32_wraps_before_addend_but_addr32nb_checks_both](../crates/bald-pe-gnu-reach/src/proofs.rs#L35) | Cover the distinct i386 wrap and AMD64 absolute ADDR32NB rules with independent wide arithmetic. Include an undefined weak target, a cancelling addend and sums just outside each limit. |
| PE6 | A | Sufficient | [pe-incr-ordered-record::runs](../crates/bald-pe-incr-ordered-record/src/ordinary.rs#L7) | [maximal_consecutive_runs](../crates/bald-pe-incr-ordered-record/src/ordinary/proofs.rs#L3) · [every_ordered_cut_is_maximal](../crates/bald-pe-incr-ordered-record/src/ordinary/proofs.rs#L62) | The first run proof fixes three starts. Walk the entire fold of four ordered ranges with varying starts, owners and flags. Compare every cut with a maximal chain, including a 64 or 65 byte gap after a nested range. |
| PE7 | A | Sufficient | [pe-write-plan::section_at_rva](../crates/bald-pe-write-plan/src/lib.rs#L834) | [earliest_numbered_section](../crates/bald-pe-write-plan/src/proofs.rs#L3) | Among three sections with arbitrary u64 geometry and ordinal, check the lowest containing base and first tie, ignoring unnumbered sections. The comparison uses widened half-open endpoints. |
| PE8 | S | Sufficient | [pe-gnu-reach::apply_relative](../crates/bald-pe-gnu-reach/src/lib.rs#L42) | [relative_write_is_exact_or_unchanged](../crates/bald-pe-gnu-reach/src/proofs.rs#L3) | In an eight-byte image, arbitrary site, target, field offset and kind. Check the exact signed value for all six GNU fast-path forms and every byte unchanged on refusal. |
| PDB1 | S | Sufficient | [pdb-msf-write::allocate_blocks](../crates/bald-pdb-msf-write/src/write.rs#L58) | [runs_agree_with_scalar_pages](../crates/bald-pdb-msf-write/src/write/proofs.rs#L3) · [sixteen_pages_follow_free_ordinals](../crates/bald-pdb-msf-write/src/write/proofs.rs#L138) · [seventeen_pages_follow_free_ordinals](../crates/bald-pdb-msf-write/src/write/proofs.rs#L145) | Compare the actual 16 and 17 page dispatch with a widened free-page oracle at every starting u32 cursor and each supported MSF block size. Check reserved slots, returned order, next cursor and overflow. Use a symbolic page probe instead of comparing vectors. |
| PDB2 | S | Sufficient | [pdb-msf::unaliased](../crates/bald-pdb-msf/src/msf.rs#L474) | [ownership_is_union_of_metadata_and_streams](../crates/bald-pdb-msf/tests/kani/msf.rs#L3) · [page_claims_preserve_multiplicity](../crates/bald-pdb-msf/tests/kani/msf.rs#L61) | A page union loses multiplicity. With two streams and two directory pages require rejection of repeated ownership within or across streams and metadata. Check map slots and out-of-file references against an independent multiset. |
| PDB3 | A | Sufficient | [pdb-dbi::build_file_info](../crates/bald-pdb-dbi/src/file_info.rs#L14) | [shared_names_use_first_offset](../crates/bald-pdb-dbi/src/proofs.rs#L68) · [file_info_decodes_module_counts_and_unique_strings](../crates/bald-pdb-dbi/src/proofs.rs#L206) | The proof supplies a header and first-owner indices. Derive counts and offsets for three modules including an empty one and repeated names. Decode independently and check unique bytes, relative offsets and padding. Keep the real empty-module regression. |
| PDB4 | A | Sufficient | [pdb-index::first_occurrences](../crates/bald-pdb-index/src/index.rs#L324) | [first_owner_across_two_chunks](../crates/bald-pdb-index/src/index/proofs.rs#L44) · [collision_owners_compare_complete_names](../crates/bald-pdb-index/src/index/proofs.rs#L123) | Bridge the shard visitor to the production equality decisions. Use colliding hashes with different full byte strings, one late duplicate and two chunks. Every row must name its first equal string independently of partition. |
| PDB5 | A | Sufficient | [pdb-dbi::checksum_offsets](../crates/bald-pdb-dbi/src/lib.rs#L231) | [checksum_positions_follow_serialized_order](../crates/bald-pdb-dbi/src/proofs.rs#L3) | Two modules with independently padded names, three records and two orders. Both end-relative checksum pointers must land at the emitted fields. Only the first input for each module owns the extra pointer. |

## Mach-O and WebAssembly

| ID | Tier | State | Production code | Kani evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| MAC1 | S | Sufficient | [macho-linkedit::append_parallel](../crates/bald-macho-linkedit/src/lib.rs#L301) | [three_pieces_tile_the_suffix_or_decline](../crates/bald-macho-linkedit/src/proofs.rs#L7) | Check the actual plan for three pieces, an existing prefix and a final gap. Every newly exposed byte must have exactly one source or zero fill. Vary the file base, empty pieces and an overlap. An ineligible plan must decline before changing the image. |
| MAC2 | S | Sufficient | [macho-strtab::commit_pending](../crates/bald-macho-strtab/src/commit.rs#L4) | [pending_slots_are_published_once_in_append_order](../crates/bald-macho-strtab/src/proofs.rs#L106) | For three pending strings split at two worker boundaries, check each byte and NUL at its recorded offset against serial append. Track initialization before exposing length and preservation of the existing prefix. |
| MAC3 | S | Sufficient | [macho-thunks::route](../crates/bald-macho-thunks/src/route.rs#L4) | [arm64_thunk_decodes_to_exact_target](../crates/bald-macho-thunks/src/proofs.rs#L5) · [direct_writer_initializes_the_shared_branch_route](../crates/bald-macho-thunks/src/proofs.rs#L65) | The encoder recovers a target. Now check two branches sharing an island when the writer can branch directly and the other cannot. Require one initialized thunk and decode both final paths to the same target. |
| MAC4 | A | Sufficient | [macho-incr-exports::lookup](../crates/bald-macho-incr-exports/src/lib.rs#L287) | [lookup_agrees_with_enumeration_through_a_terminal_prefix](../crates/bald-macho-incr-exports/src/proofs.rs#L7) · [terminal_prefix_lookup_follows_only_the_requested_offsets](../crates/bald-macho-incr-exports/src/proofs.rs#L26) | Build a terminal prefix with two siblings and vary each traversed child offset and ULEB length. Compare valid lookups with independent enumeration. Distinguish missing names from malformed traversed nodes without requiring validation of unused branches. |
| MAC5 | A | Sufficient | [macho-incr-image::write_inner](../crates/bald-macho-incr-image/src/access.rs#L46) | [writes_across_pages_are_ordered_and_out_of_bounds_writes_are_atomic](../crates/bald-macho-incr-image/src/overlay/proofs.rs#L7) · [dirty_pages_observe_overlapping_writes_and_reject_overruns](../crates/bald-macho-incr-image/tests/kani/overlay.rs#L82) | Carry two overlapping writes through page lookup and readback. Force a write equal to backing bytes after a dirty write. Compare the complete visible image with serial updates and check unchanged state after an overrun. |
| MAC6 | A | Sufficient | [macho-unwind::read_encoded](../crates/bald-macho-unwind/src/lib.rs#L394) | [encoded_pointer_width_and_application](../crates/bald-macho-unwind/src/proofs.rs#L2) | For the pointer formats and relative bases enumerated by the harness, check width and reconstructed address. The claim ends at decoding one pointer. |
| WAS1 | S | Sufficient | [wasm-incr-reframe::large_section](../crates/bald-wasm-incr-reframe/src/lib.rs#L100) | [offsets_obey_section_field_and_body_precedence](../crates/bald-wasm-incr-reframe/src/proofs.rs#L36) · [partition_selects_the_first_containing_span](../crates/bald-wasm-incr-reframe/src/proofs.rs#L73) · [offset_agrees_with_fixed_stride_at_the_cutover](../crates/bald-wasm-incr-reframe/src/proofs.rs#L120) | The two-section check takes the short path. Compare the partition search with a linear lookup on ordered disjoint spans. Exercise the caller at 32 and 33 sections around section 15, gaps and exclusive ends, with a concrete skeleton and one symbolic boundary. |
| WAS2 | S | Sufficient | [wasm-tables::layout](../crates/bald-wasm-tables/src/layout.rs#L15) | [implicit_slot_preserves_aliases](../crates/bald-wasm-tables/src/tables/proofs.rs#L3) · [actual_layout_keeps_resolved_table_identities](../crates/bald-wasm-tables/src/tables/proofs.rs#L71) · [resolved_import_precedes_the_implicit_table](../crates/bald-wasm-tables/src/tables/proofs.rs#L84) | The index shift is isolated. Exercise insertion through actual layout after resolving one import and zero to two definitions. Check alias identity, reserved references and import stability in both legacy and append modes. |
| WAS3 | S | Sufficient | [wasm-segments::containing_or_end](../crates/bald-wasm-segments/src/segments/address.rs#L48) | [overlap_and_binary_search_agree_on_priority](../crates/bald-wasm-segments/src/segments/proofs.rs#L3) · [constructed_index_matches_first_owner_then_last_label](../crates/bald-wasm-segments/src/segments/proofs.rs#L54) · [constructed_index_prefers_adjacent_start_then_empty_label](../crates/bald-wasm-segments/src/segments/proofs.rs#L88) · [constructed_index_keeps_original_owner_after_empty_gap](../crates/bald-wasm-segments/src/segments/proofs.rs#L121) | Check the constructor and query on overlap, adjacent and gap layouts, each with an empty segment. For any address, earliest containment beats the last exact end. Check every end write and project the map onto the query key. Test the full map natively. |
| WAS4 | S | Sufficient | [wasm-replace-check::claim](../crates/bald-wasm-replace-check/src/indices.rs#L160) | [predecessor_is_enough](../crates/bald-wasm-replace-check/src/indices.rs#L215) · [three_claims_preserve_the_exact_disjoint_set](../crates/bald-wasm-replace-check/src/indices.rs#L237) · [ordered_claims_respect_the_exclusive_end](../crates/bald-wasm-replace-check/src/indices.rs#L287) | The predecessor lemma assumes disjointness. Establish and preserve that premise across three claims from an empty map. Use wide arithmetic for the one-byte minimum, adjacency and overflow. A declined claim must leave all earlier claims unchanged. Check the concrete map after one insertion at every query bound. |
| WAS5 | A | Sufficient | [wasm-binary::i33_multibyte](../crates/bald-wasm-binary/src/binary.rs#L99) | [heap_operand_obeys_signed_width_and_byte_limit](../crates/bald-wasm-binary/tests/kani/i33.rs#L10) | Independently sign-extend one to five payload groups. Accept only in-range i33 values and check consumption at the fifth byte, every truncated prefix and an overlong continuation. Include the signed minimum and the largest unsigned index. |
| WAS6 | A | Sufficient | [wasm-memory-layout::place_allocations](../crates/bald-wasm-memory-layout/src/common.rs#L35) | [independent_maxima_and_aligned_ranges](../crates/bald-wasm-memory-layout/src/common/proofs.rs#L3) · [wide_common_sizes_and_alignment_obey_both_limits](../crates/bald-wasm-memory-layout/src/common/proofs.rs#L41) | The current size inputs are u32. Vary one u64 size at and above the u32 limit and one alignment exponent above 31 within the supported domain. Require rejection of overlarge sizes and compare valid placements to a wide sum. |
| WAS7 | A | Sufficient | [wasm-partial-patch::decode](../crates/bald-wasm-partial-patch/src/reuse.rs#L135) | [patch_body_and_row](../crates/bald-wasm-partial-patch/src/reuse/proofs.rs#L4) · [incomplete_or_miscounted_rows](../crates/bald-wasm-partial-patch/src/reuse/proofs.rs#L31) | One ten-byte body and one symbolic relocation row. Check kind-dependent width, offsets, all truncation points and the count cases represented in the harness. |

## Driver, metadata and shared algorithms

| ID | Tier | State | Production code | Kani evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| DRV1 | S | Sufficient | [llvm-lto-policy::ordered](../crates/bald-llvm-lto-policy/src/ordered.rs#L1) | [named_and_ordered_bits_match_each_module](../crates/bald-llvm-lto-policy/src/resolution/proofs.rs#L141) · [named_gaps_require_the_complete_discarded_prefix](../crates/bald-llvm-lto-policy/src/resolution/proofs.rs#L215) · [ordered_rows_require_the_exact_module_and_symbol_counts](../crates/bald-llvm-lto-policy/src/resolution/proofs.rs#L189) | Two modules with two symbols each. Compare named and ordered resolution encodings with a per-file reference, including differing symbol orders. Reject wrong module counts, wrong ordered lengths and missing required mappings. Preserve the discarded-symbol exception. |
| DRV2 | A | Sufficient | [driver-options-trie::lookup](../crates/bald-driver-options-trie/src/lib.rs#L25) | [lookup_matches_each_grammar_independently](../crates/bald-driver-options-trie/src/proofs.rs#L18) | Three overlapping option spellings with a short alias and a long equals form. Compare the two returned masks to a linear matcher for each participating grammar. Check exact-name priority and the longest joined prefix. |
| DRV3 | A | Sufficient | [response::expand_cli](../crates/bald-response/src/lib.rs#L160) | [native_response_expansion_opens_the_readable_file_or_retains_the_missing_filename](../crates/bald-response/tests/native_response_ownership.rs#L388) · [outer_files_produce_exact_response_frames](../crates/bald-response/tests/native_response_ownership.rs#L567) · [empty_child_response_still_returns_a_frame](../crates/bald-response/tests/native_response_ownership.rs#L627) · [ordinary_child_response_has_two_words](../crates/bald-response/tests/native_response_ownership.rs#L601) · [cli_dispatch_supplies_the_initial_expansion_state](../crates/bald-response/tests/native_response_ownership.rs#L439) · [missing_child_response_retains_the_decoded_marker](../crates/bald-response/tests/native_response_ownership.rs#L653) · [empty_child_resumes_the_outer_tokens](../crates/bald-response/tests/native_response_ownership.rs#L712) · [outer_escaped_response_tokens](../crates/bald-response/tests/native_response_ownership.rs#L800) · [escaped_references_preserve_expansion_order](../crates/bald-response/tests/native_response_ownership.rs#L728) · [missing_escaped_marker_stays_literal](../crates/bald-response/tests/native_response_ownership.rs#L720) · [nested_response_tokens](../crates/bald-response/tests/native_response_ownership.rs#L821) · [nested_response_files_splice_tokens_in_place](../crates/bald-response/tests/native_response_ownership.rs#L704) · [missing_outer_file_preserves_the_entire_command](../crates/bald-response/tests/native_response_ownership.rs#L736) · [outer_plain_response_tokens](../crates/bald-response/tests/native_response_ownership.rs#L777) · [decoded_child_response_has_two_words](../crates/bald-response/tests/native_response_ownership.rs#L679) · [decoded_prefix_survives_child_tokens](../crates/bald-response/tests/native_response_ownership.rs#L841) · [escaped_word_stops_at_the_outer_tail](../crates/bald-response/tests/native_response_ownership.rs#L491) · [empty_child_has_no_response_tokens](../crates/bald-response/tests/native_response_ownership.rs#L861) | Check two-level expansion for five fixed Unix ld.lld commands with fixture reads. Connect CLI dispatch, file expansion, tokenization and the shared traversal using checked storage and verified transitions. Compare every output token, including escaped markers, missing files and an empty child. |
| DRV4 | A | Sufficient | [eh-frame-rewrite::locations](../crates/bald-eh-frame-rewrite/src/cfi.rs#L19) | [skip_expression](../crates/bald-eh-frame-rewrite/src/cfi/proofs.rs#L31) · [skip_leb](../crates/bald-eh-frame-rewrite/src/cfi/proofs.rs#L36) · [mixed_operands_preserve_set_location_offsets](../crates/bald-eh-frame-rewrite/src/cfi/proofs.rs#L45) | An expression or LEB skip can change which later bytes are rewritten. Compose two mixed CFI instructions and a set-location operand. Compare recorded offsets to an independent walk and reject each truncated operand. |
| DRV5 | A | Sufficient | [eh-frame-read::next](../crates/bald-eh-frame-read/src/lib.rs#L186) | [dwarf32](../crates/bald-eh-frame-read/src/proofs.rs#L57) · [dwarf64](../crates/bald-eh-frame-read/src/proofs.rs#L62) · [mixed_formats_advance_to_the_terminator_or_fail_once](../crates/bald-eh-frame-read/src/proofs.rs#L68) | Feed one short and one extended record in sequence followed by a terminator. Check the second cursor, ID width and termination on every cut. Reject lengths that cannot be represented without wrapping. |
| DRV6 | A | Sufficient | [bumpalloc-classes::class_of](../crates/bald-bumpalloc-classes/src/lib.rs#L17) | [least_sufficient_bucket](../crates/bald-bumpalloc-classes/src/proofs.rs#L2) | Every positive request through the magazine limit selects the least sufficient class. Reclassifying the resulting capacity preserves the class. |
| DRV7 | A | Sufficient | [call-graph-sort::new](../crates/bald-call-graph-sort/src/cdsort.rs#L84) | [total_score_order](../crates/bald-call-graph-sort/tests/proofs/cdsort.rs#L3) | For all f64 score bits and tie-break tuples compare cached key ordering with the total order of negated scores. Includes signed zero and NaN representations. |

## Optional refinements

All six optional rows now have symbolic checks. For OPT5, the production
writer streams the interior of a JSON string into a formatter. Kani passed
four arbitrary Unicode scalars through the writer and an independent
escape decoder. The sink has space for 24 characters, enough for four
hexadecimal escapes. The three witnesses exercise that maximum, short
escapes and all UTF-8 widths. Shifting the high hexadecimal digit by five
instead of four failed the decoded character comparison. The proof took
45 seconds on the shared four-core host.

The [trace test](../crates/bald-timing/tests/trace.rs) checks actual UTF-8
serialization through the timer and output transaction. A JSON parser
recovers all 1,112,064 Unicode scalar values in 1,086 batches as well as
2,049 short names including the empty name. This complements the
four-character proof, which reasons about scalars at the formatter boundary.

| ID | Tier | State | Production code | Kani evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| OPT1 | B | Sufficient | [call-graph-sort::remove_at](../crates/bald-call-graph-sort/src/cdsort/queue.rs#L73) | [remove_preserves_queue_and_positions](../crates/bald-call-graph-sort/tests/proofs/queue.rs#L4) · [replacing_an_edge_preserves_survivors_and_pops_the_minimum](../crates/bald-call-graph-sort/tests/proofs/queue.rs#L82) | Remove any member of a valid six-edge heap, replace it under the same ID and pop the minimum. Compare survivors, reverse indices and heap order after each step against a flat list with IDs assigned by initial position. |
| OPT2 | B | Sufficient | [input-cache-merge-scan::encode_into](../crates/bald-input-cache-merge-scan/src/lib.rs#L54) | [two_section_layout](../crates/bald-input-cache-merge-scan/src/proofs.rs#L4) · [empty_first_matches_the_wire_image](../crates/bald-layout-bin-merge-scan/tests/proofs/mixed.rs#L140) · [decode_empty_after_populated](../crates/bald-layout-bin-merge-scan/tests/proofs/mixed.rs#L194) · [decode_empty_at_start](../crates/bald-layout-bin-merge-scan/tests/proofs/mixed.rs#L187) · [decode_populated_at_start](../crates/bald-layout-bin-merge-scan/tests/proofs/mixed.rs#L201) · [grouped_comparisons_cover_each_shard_boundary](../crates/bald-layout-bin-merge-scan/tests/proofs/mixed.rs#L41) · [populated_first_matches_the_wire_image](../crates/bald-layout-bin-merge-scan/tests/proofs/mixed.rs#L148) · [decode_populated_after_empty](../crates/bald-layout-bin-merge-scan/tests/proofs/mixed.rs#L180) | For 17 offsets, encode an empty section and a one-fragment section in either order. Check all bytes, decode both IDs against the same wire layout and reject a 33-offset reader. |
| OPT3 | B | Sufficient | [pool-topology::distinct_core_mask](../crates/bald-pool-topology/src/lib.rs#L507) | [allowed_representatives](../crates/bald-pool-topology/tests/proofs/lib.rs#L4) · [invalid_sibling_groups](../crates/bald-pool-topology/tests/proofs/lib.rs#L38) · [capped_representatives_across_words](../crates/bald-pool-topology/tests/proofs/lib.rs#L70) | For two sibling classes across a machine-word boundary, compare every selected bit to the capped list of lowest allowed members. Retain the six-CPU checks including malformed groups. |
| OPT4 | B | Sufficient | [pdb-index::compare](../crates/bald-pdb-index/src/index.rs#L72) | [first_folded_difference_wins](../crates/bald-pdb-index/src/index/proofs.rs#L3) · [long_names_compare_length_before_folded_bytes](../crates/bald-pdb-index/tests/proofs/folded.rs#L36) · [folded_tails_follow_the_first_word](../crates/bald-pdb-index/tests/proofs/folded.rs#L17) | Check length precedence at the folded comparator's public caller and the first differing byte after a shared word prefix. Include unequal tails with one full word and retain the nine-byte case. |
| OPT5 | B | Sufficient | [timing::json_escape](../crates/bald-timing/src/lib.rs#L335) | [trace_name_round_trips](../crates/bald-timing/src/proofs.rs#L53) | For four characters including a control character and a multibyte scalar, check trace string round-trip with an independent reader. Prefer the regular parser test unless trace validity becomes a release criterion. |
| OPT6 | B | Sufficient | [input-rank::scan_ranks](../crates/bald-input-rank/src/lib.rs#L17) | [one_step_per_group_run](../crates/bald-input-rank/src/proofs.rs#L27) | Five arbitrary group bytes and a base with room for five steps. Check prefix ranks including consecutive ungrouped inputs and a returning group. |

## Use other evidence

The following native checks ran on Linux x86-64 based on `f85ed480bd`.
They do not contribute to the Kani count.

- **ALT1**. [Fault injection and child exits](../crates/bald-atomic-write/src/failures.rs)
  exercise metadata, exchange and rename errors on a real filesystem.
  For each API the parent reopens the file after the child stops at creation,
  partial write, complete write and publication before cleanup. Compare
  the entire old or new file and any remaining temporary file. Ignoring
  a rename error or writing the destination early failed these checks.
  This establishes visibility after process exit on the live filesystem.
  Power loss and persistence after reboot remain untested.
- **ALT2**. [Two jobserver clients](../crates/bald-jobserver-unix/src/lib.rs#L508)
  compete for two distinct bytes in one FIFO. The child shuts down with
  both leased and a third request pending. It must finish within the
  deadline and return each byte once. Losing a byte failed the count.
  This covers cancellation, excluding abrupt death.
- **ALT3**. [LLVMgold host comparison](../crates/bald-lto-index/tests/plugin_hosts.rs)
  offers two bitcode modules separated by an unclaimed input. Local
  and isolated hosts must agree on the claimed indices, symbol names
  and every generated object byte. With `disable-output`, an isolated
  child exits before replying. The caller must report that exit.
  Misassigned symbols, duplicated objects and a bare EOF each failed
  their corresponding comparison.
  Tested with LLVM 18 on x86-64 Linux. The test needs llvm-config,
  llvm-as and LLVMgold. Other plugins and target machines are outside it.
- **ALT4**. [Reference decoder](../crates/bald-debug-compress/tests/levels.rs#L132)
  checks five Zstandard streams with one to three frames, including empty input.
  The zstd 1.5.7 CLI recovered every byte and rejected 15 damaged
  streams with truncation, checksum or magic errors. Keeping just the
  first frame failed on the first multi-frame input. Hosts without
  the CLI skip this independent check.
- **ALT5**. The [worker sweep](BENCHMARKS.md#automatic-workers-with-warm-and-evicted-inputs)
  compares automatic selection to explicit widths under identical flags.
  The local smoke test used an existing debug binary and a 4 MiB ELF
  input with automatic, one and two workers. Both runs produced the same
  bytes, with 100% and 0% measured input residency. This host has five
  visible CPUs and a four-CPU quota. It cannot reach the 12-worker
  threshold. Release timings on the representative corpus across larger
  hosts remain open. The policy is unchanged.
- **ALT6**. [Two waiting workers](../crates/bald-output-populate/src/lib.rs#L302)
  exercise a single stop or release signal before or after waiting,
  at both start and progress gates. A further 100 races exercise
  notification during entry to the wait. Waking only one blocked
  worker failed the deadline. These schedules do not exhaust all
  possible interleavings.

The ALT2 and ALT6 tests each passed 50 repeated runs. The optimized
x86-64 instructions for the file replacement, jobserver and output
preparation paths matched the previous implementations.

| ID | Tier | State | Production code | Kani evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| ALT1 | C | Unsuitable | [atomic-write::replace_impl](../crates/bald-atomic-write/src/lib.rs#L26) | [ordinary_publication_preserves_the_previous_generation_on_error](../crates/bald-atomic-write/src/proofs.rs#L146) · [exchange_or_fallback_publishes_once_and_cleans_up](../crates/bald-atomic-write/src/proofs.rs#L151) | Kani checks publication order, errors and cleanup assuming atomic filesystem operations. Fault injection, child exits and concurrent readers check visibility on a live filesystem. Durability across power loss depends on filesystem persistence semantics. |
| ALT2 | C | Unsuitable | [jobserver-unix::run](../crates/bald-jobserver-unix/src/lib.rs#L155) | [cancellation_returns_the_exact_bytes](../crates/bald-jobserver-unix/src/proofs.rs#L8) · [transient_errors_retry_only_the_unsent_byte](../crates/bald-jobserver-unix/src/proofs.rs#L59) | Kani checks byte accounting and retries. Loom checks shutdown interleavings. Progress still depends on real pipe scheduling and wakeups, exercised by the timed two-process FIFO test. |
| ALT3 | C | Unsuitable | [lto-index::claim_many](../crates/bald-lto-index/src/host.rs#L57) | [drain_after_first_claim_error](../crates/bald-lto-session-wire/src/proofs.rs#L5) | Kani checks callback order and draining after an error. Native tests compare the real plugin hosts, generated code and process failures. The pure resolution ordering rule is tracked in DRV1. |
| ALT4 | C | Unsuitable | [debug-compress::zstd](../crates/bald-debug-compress/src/lib.rs#L66) | [references_and_literals_restore_exact_bytes](../crates/bald-debug-compress/src/proofs.rs#L5) · [combine_matches_one_adler_step](../crates/bald-debug-compress/src/proofs.rs#L35) | Kani checks cache reconstruction and checksum composition. Independent Zstandard and zlib decoders exercise real streams and damaged inputs. |
| ALT5 | C | Unsuitable | [pool-policy::automatic_route](../crates/bald-pool-policy/src/lib.rs#L313) | [automatic_expansion_respects_capacity_and_volume](../crates/bald-pool-policy/src/proofs.rs#L18) · [fallback_and_explicit_widths_stay_within_budget](../crates/bald-pool-policy/src/proofs.rs#L59) | Kani checks deterministic worker budgets and route thresholds. Measure actual latency with matched release sweeps under verified residency. Wider hosts and the Mold captures are needed to tune the policy. |
| ALT6 | C | Unsuitable | [output-populate::wait_for_progress](../crates/bald-output-populate/src/control.rs#L213) | — | Loom checks bounded interleavings for start, progress, file growth and cancellation. Native tests exercise the real condition variable. Scheduler fairness and arbitrary worker counts remain outside both checks. |

### ALT1 publication and cleanup

The [production publication code](../crates/bald-atomic-write/src/lib.rs#L70)
makes the decisions for both APIs. Kani 0.68.0 checked a single publication
against a model with a missing destination, regular file, directory or
symlink. It varied creation, writing, metadata lookup, exchange and rename
results independently. The model treats a failed write as a partial image
and successful rename and exchange as atomic. It assumes failed operations
leave the destination unchanged and an armed guard can remove its file.

The proofs check that only a completed write can reach publication,
that exchange is attempted only for a known regular file, and that
fallback and error propagation agree with the final destination.
After exchange the guard removes the old generation. After rename a
different creator can immediately reuse the source name. The guard must
leave it alone. The rename operation consumes the guard and disables
cleanup on success because
`TempPath::keep` can set attributes at that name on Windows.

Both proofs reached all their goals (7 ordinary, 11 exchange). Kani
caught five mutations covering ignored writer and rename errors, an
armed guard after rename, exchange on a non-regular destination and
skipping fallback on exchange failure.

On Linux x86-64 all 13 native tests passed 50 consecutive runs on
OverlayFS and a separate run on tmpfs.

- [Faults and interruptions](../crates/bald-atomic-write/src/failures.rs)
  include failing rename after failed metadata lookup and recreating the
  temporary name with a read-only file. A child exits at each of four
  stages with either API and both absent and existing destinations.
- The [reader race](../crates/bald-atomic-write/tests/exchange.rs) now
  exercises both APIs. The [overlap test](../crates/bald-atomic-write/tests/overlap.rs)
  pauses two writers after 4,095 bytes, then releases them in turn.
  Eight cases cover both APIs for each writer and acceptance or rejection
  of the second image. Fresh opens see the latest successful publication.
  Handles opened earlier retain their complete generation. A syscall trace
  confirmed six ordinary renames and six successful exchanges in one run.

In isolated copies, the native tests also caught truncating the image,
ignoring the writer's error, exchanging a symlink and leaving the guard
armed after rename.

The native checks cover the live filesystem. Power loss, persistence after
reboot and platform-specific behavior on other hosts remain outside this run.
Reproduce the proofs, mutation checks and native suite with

```sh
python3 scripts/kani.py --parallel bald-atomic-write
python3 scripts/kani-mutations.py ALT1
cargo test --locked -p bald-atomic-write
```

### ALT2 cancellation and token accounting

Each successful read transfers one byte to the client. On orderly shutdown
every byte must go back exactly once, including a read that finishes after
cancellation. Equal bytes count separately. The [transfer code](../crates/bald-jobserver-unix/src/tokens.rs)
is shared by the client and the checks below.

- Kani 0.68.0 checked every idle count for up to three held bytes and
  one optional late read. It checked the exact idle batch and final
  drain, including a second empty drain. A separate harness checked
  three bytes with four arbitrary write attempts (success, interrupted
  or would block) followed by successful writes. All seven coverage
  goals were reached.
- The [Loom tests](../crates/bald-jobserver-unix/tests/loom.rs) use a byte
  queue and a gate with one lease. Loom 0.7.3 explored 14 executions
  racing a blocking read against shutdown, including one read after the
  signal. In 1,398 executions racing an idle return against new demand
  and shutdown, the worker reacquired the returned byte 188 times.
  Each execution checked the gate count, write count and final bytes.
  Both searches used at most three threads and no preemption, time or
  permutation cutoff.
- The [native test](../crates/bald-jobserver-unix/src/lib.rs#L570) leased
  260 bytes including duplicates, returned and reacquired batches of
  1, 17, 129 and 260, then cancelled with a request pending. This passed
  with both an anonymous pipe and a FIFO. It and the competing-process
  test each passed 50 consecutive runs on Linux x86-64.

Kani caught dropping a late read, splitting the wrong idle batch, changing
a byte and skipping a blocked write. In isolated copies, Loom caught
opening the gate before joining the helper, dropping a late read, skipping
an idle return, duplicating the final return and allowing a worker to
read after shutdown.

The checks assume valid idle counts, a helper that can finish and writes
that eventually succeed. Permanent I/O errors, abrupt process death,
scheduler fairness and macOS signal delivery remain outside this evidence.
Reproduce the checks on Linux x86-64 with

```sh
python3 scripts/kani.py --parallel bald-jobserver-unix
python3 scripts/kani-mutations.py ALT2
cargo test --locked -p bald-jobserver-unix -- --nocapture
```

### ALT3 local and isolated plugin hosts

The two hosts disagreed on archive members offered only for inspection.
The isolated host treated them as used, so the v2 test plugin exposed
symbols that the local host suppressed. The batch now carries a use flag
per input. [Archive selection](../crates/bald-link-lto/src/lib.rs#L162)
looks up the flag by the original input position even in public index order.

A failed first claim followed by a 2 MiB request also reproduced a broken
pipe in place of the plugin diagnostic. The [worker](../crates/bald-lto-session-wire/src/lib.rs#L63)
now consumes the remaining frames without calling the plugin again.
For up to four complete frames Kani 0.68.0 checked ordered delivery of
indices and use flags through the first failure, full consumption and
preservation of that error. A separate step starts with an arbitrary
prior result and checks polling, callbacks and error precedence for a
frame, a transport failure or EOF. All eight coverage goals were reached.
Stopping early, continuing callbacks and swallowing the error each failed
the expected assertion. Native wire tests check frame boundaries, every
truncated prefix of a three-input batch and an invalid use flag.

The [host comparison](../crates/bald-lto-index/tests/plugin_hosts.rs)
passed 30 consecutive runs on Linux x86-64 with LLVM 18.1.8.

- The [independent GNU ABI probe](../crates/bald-lto-index/tests/probe/mod.rs)
  exercises both hosts even without LLVMgold. It checks mixed probe and
  used members, handles across batches, symbol attributes including a
  size above 4 GiB, COMDAT keys, repeated libraries, search paths, typed
  load failures, claim and finish errors, and descriptor counts.
- LLVMgold receives a strong definition, an unclaimed input, a hidden
  weak definition in a COMDAT and a module with no exports. The hosts
  must agree byte for byte, remove generated files on cleanup and
  produce objects that link and return the expected values. A worker
  exit during `disable-output` must be reported and leave the session closed.

Separate mutations of the single and batched use flags, symbol size,
COMDAT keys, library list and cleanup each failed the native comparison.
Kani assumes a complete stream of decoded frames. Plugin execution,
process lifetime and transport errors still require integration tests.
The C probe needs `cc`. The LLVM portion also needs `llvm-config`,
`llvm-as` and `LLVMgold.so`. Reproduce with

```sh
python3 scripts/kani.py --parallel bald-lto-session-wire
python3 scripts/kani-mutations.py ALT3
cargo test --locked -p bald-lto-index -p bald-lto-session-wire -p bald-link-lto-generated
```

### ALT4 compressed debug streams

Both codecs use the same cache record decoder. Kani checks that two
two-byte references around a literal reconstruct exactly five bytes
from a four-byte source, for arbitrary source bytes, literal, byte-sized
offsets and every truncation of that record. References can overlap,
repeat or appear in reverse order. A second proof checks combining an
arbitrary reduced Adler-32 state with one byte against the RFC 1950
recurrence. All seven coverage goals were reached. Mutations that
accepted a short result, changed a literal or shifted the Adler sum
each failed the intended assertion.

The [decoder tests](../crates/bald-debug-compress/tests/levels.rs#L65)
check byte-identical compression with one and four workers for 12 edge
lengths and six seeded lengths. The zstd CLI checked 18 complete streams
and all 29 constituent frames. It rejected 87 cases of truncation,
damaged magic or damaged checksums, including damage inside a sequence
of frames. Python's zlib checked 72 streams at levels 0, 1, 6 and 9.
The strict reader rejected 288 truncated, corrupted or trailing-data cases.
In isolated builds, reversing the frames or dropping all but the first
failed at 262,145 input bytes. Flipping the final Adler-32 sum failed
the independent zlib check.

These tests require both tools for full coverage and skip the respective
decoder if absent. The proofs cover the record shape and checksum step
above. Codec interoperability and longer inputs rely on testing.

```sh
python3 scripts/kani.py --parallel bald-debug-compress
python3 scripts/kani-mutations.py ALT4
cargo test --locked -p bald-debug-compress -- --nocapture
```

### ALT5 worker selection

Kani checks production routing for 1 to 4,096 available or explicitly
requested workers, slice-sized input counts, optional byte estimates,
and arbitrary expanded unit and byte counts. The automatic proof checks
admission, initial and post-expansion widths and the late 16-worker
decision. The second checks that the SMT cap, single-pool fallback,
refinement and explicit wide routes stay within budget. All 12 coverage
goals were reached. The tests caught four mutations at the intended
assertions, covering the minimum capacity, late expansion boundary,
refinement budget and explicit transition boundary.

The [release measurements](BENCHMARKS.md#automatic-workers-with-warm-and-evicted-inputs)
compare automatic selection with five explicit limits at two CPU
affinities. A four-CPU quota limits the automatic measurements to the
fallback. Explicit oversubscription cannot establish the performance of
a 12- or 16-worker route on a larger host. The policy is unchanged.

```sh
python3 scripts/kani.py --parallel bald-pool-policy
python3 scripts/kani-mutations.py ALT5
cargo test --locked -p bald-pool-policy
cargo test --locked -p bald-test-support-python --test tooling cold_inputs -- --ignored --test-threads=1
```

### ALT6 worker wakeups under Loom

The [Loom tests](../crates/bald-output-populate/tests/loom.rs) compile the
[production controller](../crates/bald-output-populate/src/control.rs) with
Loom atomics, mutexes and condition variables. The adapters implement
`bald_par`'s closure interface and recheck the predicate after reacquiring
the lock. The tests run as part of the Linux x86-64 workspace tests.
To see the counts for each scenario, run

```sh
cargo test --locked -p bald-output-populate --test loom -- --nocapture
```

With Loom 0.7.3 on top of `6eabffa032`, eight scenarios completed 44,007
executions. Each requires witnesses with zero, one and two waits. The
search uses at most three threads with no preemption, duration or
permutation cutoff. The tests check the witnesses independently of the execution count.

- Two workers race one signal at the start gate (resume or stop), at
  the byte limit (settle or stop) or at the file end (request growth).
  Both must return with the right state. File extension waits until both
  have joined so its second signal cannot hide a missed wake.
- A reused page bypasses a hold. A fresh worker can wake on a range
  update, find the hold still in place and sleep again until settlement.
- After resume, the preparing thread can start a worker while the layout
  thread advances the limit or stops preparation. Both gates can block
  in one execution.

In separate copies of the same tree, waking one waiter, dropping the
notification lock, skipping the growth notification and replacing
`fetch_max` with `fetch_min` in `reach` each caused a Loom deadlock.
Ignoring the fast hold failed the fresh worker's release assertion.

Loom models the controller's synchronization. It does not establish OS
scheduler fairness, filesystem behavior, Rayon scheduling, arbitrary
worker counts or all hardware memory reorderings. The native tests above
still exercise the platform primitives.

## Additional initialization sites

| ID | Tier | State | Production code | Kani evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| INIT1 | S | Sufficient | [parallel-write::in_ordinal_order](../crates/bald-parallel-write/src/lib.rs#L471) | [bitmap_is_order_independent](../crates/bald-parallel-write/src/lib.rs#L397) · [three_ranks](../crates/bald-parallel-write/src/lib.rs#L411) · [marked_ordinals_publish_in_serial_order](../crates/bald-parallel-write/src/proofs.rs#L38) | Carry rank arithmetic through the actual marking and writing passes. Two parts spanning the 64-bit boundary must produce serial ordinal order with no holes. Check that duplicates and padding ordinals cannot reach publication. |
| INIT2 | S | Sufficient | [parallel-write::append_runs](../crates/bald-parallel-write/src/append.rs#L4) | [three_runs_extend_only_the_reserved_suffix](../crates/bald-parallel-write/src/proofs.rs#L169) | Three runs, including an empty run, and a nonempty prefix. Each copied range must lie inside reserved spare capacity and the concatenation must preserve the prefix. Force the parallel planning path with a reduced threshold. |
| INIT3 | S | Sufficient | [bucket-sort::serial_ranges](../crates/bald-bucket-sort/src/lib.rs#L46) | [scatter_visits_every_slot_once](../crates/bald-bucket-sort/src/lib.rs#L219) · [serial_publication_requires_the_counted_histogram](../crates/bald-bucket-sort/src/proofs.rs#L25) | Exercise serial high-bit bucketing with four keys. Vary placement after counting, including mismatches that stay within the allocation. Last-bucket overfill panics before the cursor guard. No partially initialized vector may be read as sorted values. Check the final cursor guard. |
| INIT4 | S | Sufficient | [bucket-sort::scatter](../crates/bald-bucket-sort/src/scatter.rs#L46) | [scatter_regions](../crates/bald-bucket-sort/src/lib.rs#L204) · [scatter_visits_every_slot_once](../crates/bald-bucket-sort/src/lib.rs#L219) · [published_scatter_matches_stable_bucket_ranks](../crates/bald-bucket-sort/src/proofs.rs#L139) | Carry the region and visitation lemmas through final publication for two nonempty runs and one empty run. Check that every written index stays in its assigned bucket and the exposed prefix is a permutation. |
| INIT5 | S | Sufficient | [dso-definitions::finish](../crates/bald-dso-definitions/src/lib.rs#L189) | [three_runs_preserve_base_and_versioned_owners](../crates/bald-dso-definitions/src/list_proofs.rs#L69) | Three lists including an empty middle list. Check exact partition of the two output arrays and row-wise key to symbol association under arbitrary part completion order. |
| INIT6 | S | Sufficient | [eh-frame::collect_parallel](../crates/bald-eh-frame/src/collect_parallel.rs#L10) | [every_planned_slice_matches_the_serial_prefix](../crates/bald-eh-frame/tests/kani/parallel.rs#L253) · [section_plans_publish_exactly_the_serial_fragments](../crates/bald-eh-frame/tests/kani/parallel.rs#L282) | Two input sections and one filtered fragment. Compare the count pass with emitted slices, including a final parsed FDE that names a missing CIE. A failed pass must not expose fragments. A successful one must match the serial prefix order. |
| INIT7 | S | Sufficient | [elf-replace-index::named](../crates/bald-elf-replace-index/src/named.rs#L3) | [sorted_hash_lookup_preserves_each_collision](../crates/bald-elf-replace-index/src/proofs.rs#L57) · [every_index_row_has_its_own_table_and_ordinal](../crates/bald-elf-replace-index/src/construction.rs#L118) | Check construction before lookup. Two tables with duplicate hashes and one empty table must initialize every slot with the correct owner and row before sorting. Compare the multiset to the input. |
| INIT8 | S | Sufficient | [elf-replace-symtab::rewrite](../crates/bald-elf-replace-symtab/src/lib.rs#L52) | [live_owners_publish_the_winning_body_and_pin](../crates/bald-elf-replace-symtab/src/definition/proofs.rs#L9) · [retained_shares_follow_the_winning_owner](../crates/bald-elf-replace-symtab/src/proofs.rs#L80) | For three shares with deletions and a winner change, compare every retained symbol position with serial filtering. Verify there is no gap or double write when a share becomes empty. |
| INIT9 | S | Sufficient | [input-cache-io::read_candidate_bytes](../crates/bald-input-cache-io/src/read_candidate.rs#L3) | [only_a_complete_candidate_read_is_published](../crates/bald-input-cache-io/src/read_proofs.rs#L3) | For up to three short reads, model rustix appending exactly the bytes returned to the vector. Check length changes, retryable errors, early EOF and failure. Only a complete read may return the expected byte vector. Retain OS integration tests. |
| INIT10 | S | Sufficient | [layout-assign-symbols::collect_global_records](../crates/bald-layout-assign-symbols/src/collect.rs#L2) | [collecting_two_chunks_initializes_even_on_error](../crates/bald-layout-assign-symbols/tests/kani/collect.rs#L39) | Check an optional record for each of four globals in two chunks. Include discarded symbols and a worker reporting an error. Check every active symbol is visited once even after an error, swept symbols stay untouched, and successful output keeps its input order. |
| INIT11 | S | Sufficient | [layout-bin-merge-dedup::dedup_frags](../crates/bald-layout-bin-merge-dedup/src/lib.rs#L607) | [representative_results_expand_in_fragment_order](../crates/bald-layout-bin-merge-dedup/tests/kani/representatives.rs#L53) | Use two representative scans, one alias and two shards. Track writes to representative results before expansion and compare the expanded offsets to serial deduplication. Include a collision with distinct strings. |
| INIT12 | S | Sufficient | [layout-bin-merge-grouped::scan](../crates/bald-layout-bin-merge-grouped/src/lib.rs#L94) | [empty_group_preserves_each_fragment_and_shard](../crates/bald-layout-bin-merge-grouped/src/proofs.rs#L215) | Check both scan and dedup for three groups and two shards. Each source fragment must have exactly one metadata row, then exactly one result from its assigned shard. Require a skipped or empty group to preserve the next group's base. |
| INIT13 | S | Sufficient | [layout-dyn-info::build_large](../crates/bald-layout-dyn-info/src/dynsym.rs#L129) | [two_runs_publish_each_hash_and_byte_once](../crates/bald-layout-dyn-info/src/dynsym/proofs.rs#L59) · [name_copy_preserves_neighbors](../crates/bald-layout-dyn-info/src/dynsym/proofs.rs#L104) | Four names including an empty and repeated string. Reduce the large-table threshold. Every hash row and appended string byte must have one writer. Compare offsets, terminators and hash identities to a serial builder. |
| INIT14 | S | Sufficient | [layout-merge-types::build_bucket](../crates/bald-layout-merge-types/src/lib.rs#L802) | [compact_bounds_match_every_fragment_search](../crates/bald-layout-merge-types/tests/kani/bucket.rs#L121) · [wide_bounds_match_every_fragment_search](../crates/bald-layout-merge-types/tests/kani/bucket.rs#L127) | Exercise both bucket representations with scaled strides. Compare every lookup bound with a sorted list of four fragments, including an empty bucket, a long gap and the final partial bucket. Track fine and coarse initialization separately. |
| INIT15 | S | Sufficient | [output-apply-merge::installed_mut](../crates/bald-output-apply-merge/src/cache.rs#L143) | [section_switch_replaces_the_prepared_cache](../crates/bald-output-apply-merge/src/proofs.rs#L132) | Drive the prepared, ordinary and lazy callback paths across two sections, including a repeated key, collision and return. Check lazy initialization, the installed section and release of the callback borrow. A read of the prepared cache must follow installation for that section. Check cache hits and misses against direct resolution. |
| INIT16 | S | Sufficient | [output-build::build_jobs_in](../crates/bald-output-build/src/lib.rs#L91) | [spans_order_nonempty_sections_by_file_offset](../crates/bald-output-build/src/proofs.rs#L29) · [dense_schedule_matches_serial_section_and_file_order](../crates/bald-output-build/src/proofs.rs#L58) | Two files and two output sections with one skipped job. Compare the prefix plan with emitted jobs. Every slot must be written once and file and section order must agree with a serial walk. Include a zero-job file. |
| INIT17 | S | Sufficient | [output-reloc-order::partition](../crates/bald-output-reloc-order/src/partition.rs#L3) | [scatter_is_a_stable_bijection](../crates/bald-output-reloc-order/src/proofs.rs#L3) · [counts_drive_stable_publication](../crates/bald-output-reloc-order/src/proofs.rs#L181) · [short_tail_preserves_order_and_neighbor](../crates/bald-output-reloc-order/src/proofs.rs#L175) | Check the count-to-scatter handoff with two chunks and different categories, including an empty category. Require initialized output before conversion and stable input order within each category. Include a short last chunk and the already-sorted bypass. |
| INIT18 | S | Sufficient | [pdb-msf::stream_reserving](../crates/bald-pdb-msf/src/stream.rs#L2) | [reserved_gather_uses_only_the_stream_prefix](../crates/bald-pdb-msf/tests/kani/stream.rs#L70) | Two short page runs, a partial last page and nonzero reserve. Compare both copy paths against concatenation clipped to the declared size. Require complete writes to the exposed prefix and no reads of spare bytes. |
| INIT19 | S | Sufficient | [pdb-type-giant::parse](../crates/bald-pdb-type-giant/src/parse.rs#L3) | [scaled_chunks_keep_records_and_rebase_references](../crates/bald-pdb-type-giant/src/proofs.rs#L77) | Use two scaled chunks containing three records of different lengths. Check count, split and fill against a serial walk. Include PCH diversion and malformed framing. Only complete chunks may become typed records. |
| INIT20 | S | Sufficient | [pdb-type-parallel::parse](../crates/bald-pdb-type-parallel/src/outcomes.rs#L13) | [source_order_beats_worker_completion](../crates/bald-pdb-type-parallel/tests/kani/outcomes.rs#L99) | Two source buffers and a server reference. Force successful, fallback and failing parse outcomes under either completion order. All slots converted to initialized outcomes must be written before choosing the first error. |
| INIT21 | S | Sufficient | [pe-icf-candidates::build_reusing](../crates/bald-pe-icf-candidates/src/build.rs#L6) | [retained_candidates_keep_fresh_indices](../crates/bald-pe-icf-candidates/src/proofs.rs#L217) | Use two objects with retained and excluded sections. Compare candidate indices and node ownership with a fresh serial construction, including reuse of an existing session and an empty object. |
| INIT22 | S | Sufficient | [pe-icf-targets::resolve](../crates/bald-pe-icf-targets/src/lib.rs#L10) | [target_ranges_match_relocation_ordinals](../crates/bald-pe-icf-targets/src/proofs.rs#L103) | With two candidate sections and three references, check the planned and emitted target counts agree and every initialized target has the expected source and ordinal. Include a singleton class that needs no target slots and mixed section and candidate targets. |
| INIT23 | S | Sufficient | [reloc-scan::seen_or_insert](../crates/bald-reloc-scan/src/import_filter.rs#L25) | [enabling_clears_every_import_slot](../crates/bald-reloc-scan/tests/kani/imports.rs#L5) · [colliding_imports_reach_the_demand_list](../crates/bald-reloc-scan-loop/tests/kani/imports.rs#L7) | Trace enablement through two competing keys sharing a direct-mapped slot. Require initialization before any enabled read and forbid a false hit suppressing a first demand. Include zero and the maximum global ID. The all-ones empty marker is outside the packed domain. |
| INIT24 | S | Sufficient | [resolve-shards::resolve_mid_exclusions](../crates/bald-resolve-shards/src/lib.rs#L387) | [ordinary_binding_step](../crates/bald-resolve-binding/src/binding_proofs.rs#L66) · [separated_shards_initialize_before_exclusions](../crates/bald-resolve-shards/tests/kani/initialization.rs#L31) | Two nonempty shards separated by an empty shard. Check prefix offsets and complete global initialization before exclusions are applied. Compare each local-to-global mapping to the concatenated serial table. |
| INIT25 | S | Sufficient | [symbol-insertion::plan](../crates/bald-symbol-insertion/src/lib.rs#L47) | [paired_keys_and_entries_follow_part_order](../crates/bald-symbol-insertion/src/proofs.rs#L86) | Three parts with one empty and one repeated name. Key and entry writes must be paired at every published slot. Check insertion order against command order across a part boundary. |
| INIT26 | S | Sufficient | [symbol-insertion-names::materialize](../crates/bald-symbol-insertion-names/src/deferred.rs#L93) | [successive_materializations_retain_prior_slots](../crates/bald-symbol-insertion-names/src/deferred/proofs.rs#L210) · [batches_preserve_prefix_and_filtered_names](../crates/bald-symbol-insertion-names/src/deferred/proofs.rs#L204) | Compare deferred and eager name materialization after two batches with a nonempty prefix. Check the same names in the same order with exactly one write to each new slot, including a filtered symbol. |
| INIT27 | S | Sufficient | [veneer-bins::new](../crates/bald-veneer-bins/src/build.rs#L15) | [filtered_sites_fill_exact_bin_ranges](../crates/bald-veneer-bins/src/proofs.rs#L134) | Two outputs and four call sites with filtering. Require exactly one initialized row per kept site, no other rows and a correct final bin sentinel. Compare against a serial histogram. |
| INIT28 | S | Sufficient | [version-script-lex::parse](../crates/bald-version-script-lex/src/export_list/runs.rs#L47) | [split_runs_write_only_complete_export_lists](../crates/bald-version-script-lex/src/export_list/proofs.rs#L166) | Force two lexer runs with a delimiter at the split. Compare symbol slices to a serial export-list scan. Malformed trailing input must decline cleanly and no unwritten global may be published. |
