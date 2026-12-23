# Observing a static ELF invocation

The [history runner](../verification/link_observed.py) builds an instrumented
`ld.lld` for the Linux x86-64 static fixtures. It records what the warm
invocation actually passed to its backend, down to the bytes sent to
preparation on a full expansion. The fresh comparison uses the ordinary
`bald-elf` executable. This complements the [input probe](link-inputs.md),
which expands the command separately with an empty cache.

## Build and scope

[The builder](../verification/link_observed_build.py) obtains the compiled
libraries and dependency directories of the locked, no-default-features
Cargo build. Where a dependency occurs twice, it requires a unique
artifact suffix in the runtime consumer's Rust metadata. It copies twelve
source directories to temporary storage, inserts observers into their
`lib.rs` files, and recompiles those crates and every dependent in the
ELF build graph in dependency order with rustc. The driver gains access to the script expression
type so the observer can inspect a constant assignment. No production
file is edited.

[The insertions](../verification/link_observe.py) require a unique source
anchor at every observation point. Twenty-two controls remove or duplicate eleven
anchors, including the preparation and completion of the shared driver
closure, the cached section comparison and the parallel patch decision. A separate check verifies
that dynamic links select the requested configuration, input and
selection observers exactly once. The static input observer rejects
shared libraries. Calls keep their original operands. Result observers
borrow values through `inspect`, `inspect_err` or a shared reference before
the caller consumes them. Input records go to temporary files and
`BALD_OBS` lines on standard error.

| Crate | Observations |
| --- | --- |
| `bald-native-runtime` | Expanded arguments, backend status, use of the cached dependency path, dependency ledger, completion and commit results |
| `bald-elf-driver` | Parsed GC and assignment values, script and direct paths, fast return, full input bytes and names, preparation result, file selection, full finish result |
| `bald-elf-relink` | Plan verdict and the results of any lazy, replacement and ordinary fast completion calls reached |
| `bald-link-outcome` | Side reports, dependency file, publication and rollback results, fast or cold abandonment branch |
| `bald-resolve-extract-pipeline` | Ordered extraction callbacks and their file and symbol causes on the [diagnostic runs](link-discovery.md) |
| `bald-elf-archive-prepare` | Final archive member order, including selections that bypass the diagnostic queue |
| `bald-elf-replace-moves` | [Requests, readers, charges and adoption rounds](link-rounds.md) |
| `bald-elf-replace-plan` | [Unpinned allocation requests, cursor state and results](link-rooms.md), [pins and ICF decisions](link-ownership.md) |
| `bald-elf-replace-relink` and `bald-elf-replace-again` | [Mapped write requests and pre-store files](link-rollback.md#real-replacement-queues) |
| `bald-input-cache-patch` | [Output comparison](../verification/link_decision_capture.py) operands and decision for every placed test section |
| `bald-output-patch` | [Validated in-place operations](../verification/link_patch_capture.py) and file bytes before the first write |
| `bald-elf-replace-spans` | Ordered free rooms and cached misses for the requested kinds |

The observed arguments omit the program name. The protocol requires the
fixture's whitespace-free tokens, direct paths, ordinary relocatables,
short archive names and optional constant assignment. The dependency
ledger may be empty when reporting is disabled. It is separate from the
[cache dependency records](link-dependencies.md).

## Evidence from the same run

Before preparation, the driver snapshots all raw objects and archive
members, including unselected members. After preparation it walks
`PreparedLink.files` and `file_indices` together, checks every name and
byte sequence against the indexed raw input, and emits the zero-based
indices in backend order. The [materializer](../crates/bald-input-materialize/src/lib.rs)
enumerates the inputs before filtering for liveness. Script assignments
do not occupy a file ordinal. The indices describe the resulting file
order, without claiming a chronology for the internal extraction queue.

In a default 109-command run, 67 commands reached preparation with
330 raw units, including eight archive members. Two failed in the full
finish call. The other 42 commands returned successfully from a fast
call, including 22 replacement successes. Fast paths report parsed
arguments and handoffs. They supply no full expansion that could be
checked against newly read raw bytes.

A separate [growing table](link-rounds.md) adds a full link with five
objects and three replacements. Together the 113 commands supplied 335
raw units in 68 full preparations and completed 45 fast links. The
[allocator replay](link-rooms.md) checks 159 decisions across these runs.

A [caller history](../verification/link_patch_history.py) changes the
encoding of two moves in each caller, edits the provider, restores both
callers and repeats the last command. Each of the four caller patches
copies around three protected relocations. All twelve retained fields
differ from the corresponding object bytes. With this history included
the 120 commands have 69 full preparations and 51 fast completions.

The [late failure checks](../verification/link_observe_failures.py)
repeat the five [dependency file failures](link-transaction.md). Each
requires the exact observed event sequence. The backend and side reports
succeeded, writing the dependency file failed, completion returned an
error and rollback succeeded. The invocation reached neither the final
publication in `complete_link` nor transaction commit. A fast service
may already have published earlier. The checks compare the abandonment
branch with both command keys on disk and inspect the old executable.
The null and busy full trials preserved the old bytes. Three withdrawals
left no file.

## Checking the stream

The [Lean recognizer](../verification/LinkObserved.lean) accepts a complete
stream only when it matches a supported path, including the precise
sequence of return values. It constructs a [Pipeline.Calls](link-pipeline.md)
witness for each path. The ordered file ordinals must agree with the
selected objects in file order, excluding the synthetic absolute definition.
The successful paths require both the cache evidence and executable
certificate. On rejection, `refusal` requires evidence of invalid resolution
and equal before and after bytes as well as the rollback path.

The [replay](../verification/LinkObservedReplay.lean) also tries dropped
events, invalid routes and configuration, reordered units, altered
selection and failed publication. The ordinary and observed histories
must match on arguments, input bytes, route statistics, dependency notes
and both output snapshots at each revision.

## From a repair decision to a fresh link

[LinkHistoryNative](../verification/LinkHistoryNative.lean) starts a
fast completion with the **preceding publication**. A null hit has no
stores. For a replacement it checks the resized preimage and executes the
ordered mapped queue. For an in-place update it checks the exact preimage
and [expands the validated plan](../verification/LinkPatchProgram.lean).
A window carries input bytes and protected relative ranges.
[The copy proof](../verification/LinkPatchWindows.lean) covers any
ordered, disjoint, in-bounds list of ranges. It preserves their old
contents and takes every other byte from the new input. The probe also
records explicit gaps, relocation writes, resize copies and slack fill
bytes. It requires no build ID and fails on code rewrites.

Lean checks the resulting candidate against the command, live fields,
forwarding entries, frame records, placement cache and dependencies.
It independently runs the fresh Lean runtime linker, then compares the
entire candidate with the post-commit snapshot. A cold or retry path
uses the full output as its input to those checks. The controls supply
wrong producers and predecessors, truncate queues, alter final bytes
and change protected windows. Removing protection from an operand or
extending it over a changed instruction fails source validation even
with the correct final snapshot.

[The history theorem](../verification/LinkHistoryAgreement.lean)
addresses any edit by its prefix, including repeated commands and
consecutive refusals. A successful edit gives the recorded dispatch
and commit, physical agreement with the freshly linked request, and an
independent sparse Lean repair from the same predecessor. On a fast
completion [each byte of each field](../verification/LinkHistoryFootprint.lean)
comes from its last covering store or the resized predecessor. That
includes the jump opcode and displacement for a forwarded entry. A
refusal requires a matching Lean resolution failure and leaves the last
publication intact. These are implications of successful replay of
the observations. Capture fidelity, the choice of operations by Rust
and the native commit itself still require separate justification.

## Runtime recovery

[The runtime guard](../verification/LinkGuardRuntime.lean) uses the same
producer and checks as the replay up to the final snapshot comparison.
It takes an invocation and an optional proposal. A proposal contains the
input report, observed calls and units, a plan, dependencies, cache and
replacement state. A full link may supply an executable. On a fast route
the only source of previous bytes is the last successful publication.
The guard builds the candidate and validates it before deciding what
to install. It does not need a reported post-link file.

[For every edit](../verification/LinkGuardRuntimeHistory.lean), starting
with arbitrary bytes and metadata, the result satisfies
[one of three cases](../verification/LinkGuardRuntimeAgreement.lean).

* A native result has the full publication evidence above, including
  both unwind indexes and any retained jump. Only the checked cache
  and replacement state accompany the executable.
* Missing or inconsistent evidence triggers sparse runtime linking on
  the original command and predecessor. A success has the exact fresh
  bytes, a proof of the stores that produced them, and no native metadata.
* A refusal has the fresh diagnostic. It changes neither the executable
  nor the cache files. Refusals may separate any two successful edits.

[The test](../verification/link_runtime_guard.py) withholds the post-link
snapshot on every fast proposal and compares the result and both cache
files after the guard returns. It then appends a valid one-byte store
to a replacement queue. Only the first unwind search key changes. It
also truncates a captured object, removes the end of the call log,
damages both kinds of cache state and omits dependencies. Two real
proposals subsequently encounter a superseded predecessor or metadata.
Each of the eight recoveries must match an independent Lean file. Two
must clear the metadata without an executable byte store. The state
transition models atomic publication. The executable test writes each
result into a separate directory.

## Choosing what to copy

The ordinary cache can compare a section with the preceding output.
The incremental layout instead saves section hashes and extra
relocation snapshots. [The command parser](../verification/LinkConfig.lean)
distinguishes the two exact argument lists, and the
[placement reader](../verification/LinkPlacement.lean) requires the
corresponding cache mode and table geometry.

For equal-size sections without relaxation, [the decision proof](../verification/LinkPatchDecision.lean)
starts with **all** the comparison inputs, including sections that
generated no operation. It skips matching sections. For non-executable
data with multiple relocation windows it keeps only changed gaps up
to eight. At nine it discards that partial list and copies around all
windows. With disjoint contributions, either strategy produces the
same complete file as copying every gap, for arbitrary prior bytes.
The [checker](../verification/LinkPatchCompared.lean) compares every
decision with the pre-validation trace and every selected range and
byte with the validated writer. [Publication](../verification/LinkPatchEvidence.lean)
connects both programs to the actual physical fields. The fresh link
still checks whether the old bytes inside the holes are valid.

[The native test](../verification/link_decision_history.py) checks six
ordinary cache patches after a cold link. It found 30 comparisons,
including executable data, a suffix-only change, eight selected runs
and both nine and ten changes. It checked 91 complete live sections
at the Bald and fresh Lean placements. Negative controls change a
comparison operand, forge a skipped section, drop a verdict, keep
a ninth change on the bounded path or switch the cache layout flag.

### Choosing a section repair

[The admission proof](../verification/aeneas/LinkDecisionAdmission.lean)
uses two functions called by [the cache patcher](../crates/bald-input-cache-patch/src/lib.rs).
For any prior and current section records, `examine` determines when
`inspect` calls the output comparison, consults a deferred table,
skips the section, rejects the patch, selects protected copies or
requests transplant checks. It also covers callbacks that would
fail if forced. An unrepresentable new length refuses the patch
before comparison, even when its low 32 bits equal the cached length.
A changed size or window fingerprint cannot authorize an ordinary
output-comparison copy. For a same-size job without deletions,
`placement` tracks the input offset, output offset, complete window
union or gap vector and untouched tail through Rust's `restore`.

These statements are about the actual branches on the supplied
records. They leave fingerprint production, the identity of deferred
tables and the additional admission checks for resize to the caller.

### Reading the section cache

Three flag bits encode a single comparison mode. A row with multiple
mode bits could pass the length checks for an ignored section while
the selection function treated it as hashed. The decoder now rejects
those rows. [The regression](../crates/bald-input-cache-fingerprint/tests/patch_blob.rs)
tries all 256 flag bytes between two hashed rows. It also checks the
sparse offsets before and after every accepted mode.

[The flag proof](../verification/aeneas/LinkBuilderCache.lean)
computes Rust's result for every byte and for an absent index.
[The size-word check](../verification/aeneas/LinkBuilderPrevious.lean)
excludes precisely the conflicting patterns. For supported flags it
agrees with the sparse size and hash columns. The assembled previous
record uses the same index for all four fields.
[The offset proof](../verification/aeneas/LinkBuilderOffsets.lean)
checks both sparse slot lookups and their missing-index exits,
including a section with only one hash. Each nonzero slot names the
eight-byte word at its one-based index. Ordered slots cannot overlap.
This uses the width of Rust `u64` and assumes that the offsets fit on
the host. The proofs start from the decoded blob view. They do not
establish the integrity of the entire cache.

[The file builder](../verification/aeneas/LinkBuilderFile.lean)
checks the control flow of `build_patch_file` through decoding,
fingerprinting, the architecture, count, header, string, incremental
layout and aggregate guards, iterator initialization and the return with no deferred work.
[Each section](../verification/aeneas/LinkBuilderIteration.lean) takes
the next window union and the indexed previous record. The proof checks
the size cursor, both back edges, missing data exits, the mark in the
patch bitmap and the arguments of the constructed operation. An
unplaced change refreshes hashes without issuing an output.
[Ten closures](../verification/aeneas/LinkBuilderCallbacks.lean)
check both cache policies, the comparison and table arguments, and
the filters, addresses and values of the hash notes. The two promoted
comparison modes are checked against their Rust source expressions.
These control checks use normal returns and standard iterator and
collection behavior. The copy branch covers equal slots without
deletions. Deferred work and resize have other branches.

### From changed files to publication

[The candidate proof](../verification/aeneas/LinkCandidateFiles.lean)
takes the before and after object files, a lookup of predecessor
blobs, and the decoder, fingerprint and aggregate functions. It
checks the file guards and enumerates every section of every changed
object in order. A [row](../verification/aeneas/LinkCandidatePrepare.lean)
must either justify a skip from the old record and new fingerprint
alone or supply a placed, unrelaxed ordinary section. In particular a
matching output comparison still has to read the old mapping.

[The audit](../verification/aeneas/LinkCandidateReplay.lean) checks that
these inputs reproduce the independent forecast's bodies. This includes
the exact source bytes, windows, executable bits and hash comparisons.
Success establishes the input encoding for the translated Rust functions
and every ordered store. Every permutation of split writes gives the
forecast file. For a nonempty window-only program,
[the direct theorem](../verification/aeneas/LinkCandidateDirect.lean)
also derives acceptance by the validator and the unique publication
result for each choice of service outcomes. It allows the two sorts
to differ. The proof assumes the blob and fingerprint services, the
host capacity bound and successful forecast. It needs no observed
section decisions, validation result, queue or successor file.

[The projection](../verification/aeneas/LinkCandidateProjection.lean)
matches the two readers at the level of raw records, before either
selects a section. The contract covers the bytes, extents, flags,
fingerprints, windows, table identities, placements and sparse hash
addresses in file and section order. It assumes the x86-64 case without
deletions and representable, nonzero stored hash offsets.
[The alignment theorem](../verification/aeneas/LinkCandidateAligned.lean)
then derives the builder audit from the standalone cache check.

[The execution proof](../verification/aeneas/LinkCandidateExecute.lean)
uses those records for both the ordered output writes and the
[hash notes](../verification/aeneas/LinkCandidateNotes.lean) of a
successful repair. Hash offsets come from the translated Rust lookup.
Both an absent field and a matching hash suppress a note. The absolute
offsets fit the host. [Publication](../verification/aeneas/LinkCandidatePublication.lean)
adds the window validator, mutation route and agreement with a separate
fresh link. The raw-record contract specifies the services that the
native differential tests exercise. It leaves decoding, hashing and
the system calls outside the theorem.

[The general publication theorem](../verification/aeneas/LinkCandidateCombined.lean)
covers every decision supported by this forecast, including mixed and
empty plans. It derives the validator's reply from the cache and object
files, then [passes the returned operations](../verification/aeneas/LinkValidationPublication.lean)
to commit. It allows different sorts for validation and worker
selection. The unique result includes the mapping if written, worker
decision, ranges forwarded to publication and digests, discard request
and cache commit decision. On a clean skip the old file is already
the forecast. In each case the forecast agrees with the independently
audited fresh Lean link. Service outcomes and allocation success
remain assumptions. A failure after mutation can still require cleanup.

### From the Rust comparison to the published fields

The [Aeneas reference job](../scripts/check-aeneas.sh) translates
[`compare_output`](../crates/bald-input-patch-compare/src/lib.rs),
the explicit and regular window counts, and
[`equal_gap`](../verification/aeneas/LinkDecisionEqual.lean). The
equality proof covers the eight-byte array path and the general
slice path. The pinned fork can now translate both borrowed iterator
loops as functions, so proofs about the translated functions could
replace the control check. That has not been done. [The control checker](../verification/aeneas/LinkDecisionControl.lean)
follows their normal branches from successful slice lookup through
each back edge and return. It checks both operands of equality, the
cursor update, the sentinel, the accumulator and all three fields of
each pushed gap. It recovers the comparison limit from Rust. Changing
that constant to nine changes the recovered limit. Swapping a branch
or using the gap end as the output start fails the check.

[The scan proof](../verification/aeneas/LinkDecisionLoop.lean) handles
early exits, the trailing slice and fallback from a full accumulator.
[The dispatcher theorem](../verification/aeneas/LinkDecisionPolicy.lean)
uses these checked scans with the translated functions. Given in-bounds
equal-size, unrelaxed contributions and a sorted disjoint union of
windows, it derives the answer and the full list of selected bytes.
[The history theorem](../verification/aeneas/LinkDecisionHistory.lean)
constructs typed calls for every recorded section when the output
and window tables fit the host. They all read the same predecessor.
Their decisions match the recorded tags and their stores match the
validated writer in order, including the effects at physical fields.
A captured input slice can stand for a section in a larger object.
The proof does not recover unrelated fingerprint fields from the
trace.

The projection assumes the recorded window order, the ordinary
semantics of iterator, slice and vector operations, and successful
initial lookups. Relaxation, allocation failure, abnormal exits and
the choice to enter this comparison path are outside the conclusion.

### Deriving a complete patch without a trace

[The batch theorem](../verification/aeneas/LinkDecisionBatch.lean)
starts with placed ordinary sections, their actual cache records and
the preceding file. The inputs can mix output comparison and hashed
sections. The theorem assumes valid section and window bounds, matching
sizes and window fingerprints, and the absence of deferred metadata
or deletions. It uses the translated [decision and constructor](../verification/aeneas/LinkDecisionAssembly.lean)
to produce an ordered program. The program contains every source byte
and destination offset, including the ninth-gap fallback. A section
with an unchanged hash may be skipped only if
[all its gaps are intact](../verification/LinkPatchSelection.lean).

Before running any writes, [the compatibility check](../verification/LinkPatchPreflight.lean)
looks up each required reference byte at the proposed layout. An input
provides its own bytes outside windows. Protected bytes and bytes in
untouched sections come from the preceding file. This rules out a
stale relocation even when both supplied fingerprints match.
The check also requires disjoint destinations, valid input resolution,
complete placement and representable fields.

For any inputs satisfying those conditions, `produce` proves that
the generated writes fit, do not interfere and can be executed from
the given file. `fresh` proves agreement on all live fields and their
targets with an independently placed fresh link. Any permutation of
disjoint pieces of those stores gives the same entire repaired file.
These theorems need no recorded route, comparison result, validated
program or published image. They cover the ordinary body path. The
choice of input records and output placement, the outer file loop,
the host filesystem and actual mapping of the result are separate
obligations.

### Predicting native stores before either link

[The predictor](../verification/LinkPatchPredict.lean) reads the
previous ELF and two ordered lists of x86-64 relocatables. For every
changed object it recovers the ordinary live contributions by file and
section index. It derives the protection intervals from the current
relocations, looks up their file positions in the old executable and
checks the retained bytes before executing the selected writes.
It rejects a mismatch between the old inputs and the old file.
[The proof](../verification/LinkPatchPredictProofs.lean) accounts for
every such contribution in both directions. It checks the load mapping,
preservation of the placement metadata and agreement with a separately
placed fresh runtime link. It checks active unwind records against
each image's own functions, including functions sharing one CIE.

[The representation proof](../verification/aeneas/LinkDecisionEncoding.lean)
constructs typed calls to the translated Rust decisions for every
successful prediction on a host that can hold the file. This uses the
[section length and window count bounds](../verification/LinkPatchPredictBounds.lean).
All eligible calls projecting to those sections, policies and file
bytes produce the same ordered stores. The witnesses use representative
fingerprints. This proves independence from the particular encoding,
conditional on the projections matching. It does not reconstruct the
native cache.

[The driver](../verification/link_patch_forecast.py) runs before either
Bald invocation. The ordinary-cache fixture predicts 49 writes over six
edits. The incremental fixture predicts 35 writes over seven edits,
including changing both callers and the provider together, then no
writes on a null hit. For both cache modes the entire file must match
both production builds. The ordered offsets and bytes must match an
independent expansion of the validated native plan. Four controls
supply an incorrect input history, stale relocated or literal bytes,
or an edit inside a protected operand.

The independent forecast uses byte equality as the expected hash hit.
A [second check](../verification/LinkPatchCached.lean) starts with
the actual predecessor cache. It runs before either link too.
[The Rust reader](../verification/link_patch_inputs.rs) uses the
production patch decoder, fingerprint function with the previous
window proofs, and aggregate hash. It receives checksum-checked patch
blobs and the current objects. It has no output file argument and
never runs a comparison or a patch.

[Lean](../verification/LinkPatchRecords.lean) reads the original cache
by key and record position. It independently locates each size, hash
and placement job, checks these against Rust, and checks the shape and
aggregate guards. It uses the actual old and new hashes to select
comparisons. The complete list, including unchanged candidates and
the raw bytes under every relocation, must match the independent
forecast. [Merging touching intervals](../verification/LinkPatchUnion.lean)
preserves exactly the protected bytes. Two adjacent quadwords with
one changed gap therefore exercise the single-window branch.

[The refresh proof](../verification/LinkPatchRefreshProofs.lean)
connects the selected bodies to fresh agreement and proves the exact
word updates and frame of the predicted cache template. The driver
checks every patch blob in the successor by object name, allowing a
different entry order. This includes the 65-object parallel edit and
undo. Ten controls in each mode change the lookup, shape, previous
record, sparse offset, placement, length, policy or hash outcome,
flag encoding or untouched successor. The proof covers same-size
ordinary bodies on these direct static commands. It assumes correct
fingerprinting and cache lookup. General route selection and the
timestamps, checksums and identity fields outside patch blobs are
separate obligations.

### A section that shrinks during relaxation

[The RV64 replay](link-relaxed-history.md) follows the other branch of
the comparison. It checks deleted ranges, moved gaps and retained
instructions against fresh links and the ELF loader at each edit,
including comparisons that produce an empty patch plan.

## Both relocation writers at each edit

[Publication.operands](../verification/LinkHistoryOperands.lean) recovers
one admissible input extraction order for a checked native link and
its fresh Lean counterpart. Each live named relocation uses the same
winner. The address for the native field can be a retained entry that
jumps to the winner. The fresh file uses its own placement directly.

[Publication.translated](../verification/aeneas/LinkFreshHistory.lean)
applies the functionally translated Rust fresh and replacement writers
to every such field of a fast publication. At each placement both
writers produce the bytes actually loaded from that image and preserve
the rest of their input buffer. On the native side these bytes also
come from the recorded stores or the preceding file. The proof is for
ordinary supported x86-64 forms and any covering buffer and typed
arguments satisfying the writer's value-table and machine bounds. It
does not infer those arguments from the executable. The same job also
checks the translated writer property for every successful ordinary
Lean repair, independently of observation.

## Whole input sections

Use `LinkObservedReplay --sections` when each live input contribution
survives as one contiguous range. [The checker](../verification/LinkHistorySections.lean)
recovers separate layouts for Bald and the fresh runtime link.
For a frame section it finds the active FDE through the search index,
skipping retired entries. It checks the entire contribution and load
mapping at that placement. Reusing one folded CIE as the start of two
distinct sections fails this check.

[The Aeneas proof](../verification/aeneas/LinkBatchHistory.lean)
then starts from each physical input section and its ELF symbol and
relocation tables. At both layouts, the translated fresh and replacement
writers reproduce all mapped bytes of each initialized contribution.
Zero-fill has its own storage guarantee. The result includes edits
after a refusal. Given a valid shard partition and routing for
the input names, `Checked.scanned` uses the translated ELF readers and
ID assignment at both placements. `Checked.sharded` additionally uses
the sharded COMDAT selection. A weak and a strong query for the
same name can share a label when that revision has a winner.

[The dedicated history](../verification/link_sections_history.py)
keeps CFI on one unchanged caller through promotion, removal, archive
pulls, GC and changed assignments. It verifies 221 contributions on
each side in 26 publications and checks a duplicate-definition refusal.
The main history still uses the per-operand and unwind checks for
forwarding jumps and folded frames.

The same command snapshots also exercise [verified fallback](link-history.md#recovering-from-an-untrusted-native-plan).
This replay withholds fast-path outputs and supplies incorrect proposals
to test recovery and reuse of the last successful file.

## Validated field writes

The same Aeneas job translates
[`apply_validated_write`](../crates/bald-output-patch/src/lib.rs) and its
range and payload getters as functions. [The field theorem](../verification/aeneas/LinkFieldWrite.lean)
covers the range subtraction, mutable slice selection, access to the
eight-byte source array, copy and write-back. [The byte theorem](../verification/aeneas/LinkFieldBytes.lean)
proves that every address outside the destination keeps its value.

[LinkPatch.Field.publication](../verification/aeneas/LinkFieldProgram.lean)
applies to any accepted in-place patch of an addressable file. Its
ordered replay uses the translated operation for every store up to
eight bytes, including relocation fixups after a resize. For each such
store there is a valid Rust argument, and every possible choice of the
unused source bytes yields the same next slice. Larger copies use the
byte-store semantics. This accounts for short copies by their effects
even when Rust uses a bulk copy primitive. The proof permits overlap
between successive operations. It starts at the validated plan and
does not prove plan selection or file-system behavior.

## Extracted copy loop

The [Aeneas reference job](../scripts/check-aeneas.sh) translates the
normal control graph and typed operands of the actual
[`copy_window`](../crates/bald-output-patch-windows/src/lib.rs) from
Charon ULLBC. Starting at the successful length assertion, the
[operand interpreter](../verification/aeneas/LinkWindowOperands.lean)
tracks bounds through copies, references, comparisons and slice
indexing. The [graph check](../verification/aeneas/LinkWindowControl.lean)
follows both branch arms to the loop back edge and both suffix paths
to return. It recovers the initial cursor, both copy conditions,
both pairs of source and destination ranges and both cursor updates.
The controls change individual operands and reverse an edge.

[The iteration proof](../verification/aeneas/LinkWindowRefines.lean)
checks both slices of every copy for arbitrary input lengths and
arbitrary valid window lists. Replacing the window walk by this
projection [preserves replay](../verification/aeneas/LinkWindowHistory.lean),
including errors, the entire final file and the origin of every live
field byte. Explicit unprotected stores use the equivalent empty list
case. This proof assumes equally long input and output slices, the
iterator delivering the recorded relative ranges in order, the usual
slice and reborrow semantics and the primitive `copy_gap` copying the
two slices. The control projection does not model pointer aliasing,
the implementation of the iterator or the machine copy instructions.

## Parallel in-place writes

[The worker check](../verification/LinkPatchParallel.lean) checks
byte widths, protected ranges, file bounds and separation of the
nonempty destinations. Empty destinations produce no stores. Expanding
each copy into its gaps gives at most one writer for each byte.
[The ordering proof](../verification/LinkPatchOrder.lean) allows any
permutation of the pieces at any stride, including one-byte pieces.
Every schedule completes with the serial writer's whole file.

[Replay](../verification/LinkPatchSchedule.lean) uses reversed 8 KiB
pieces. It reads only the previous publication and the captured plan
to construct the result. Each protected byte comes from that publication,
each uncovered byte comes from the new input, and every byte outside
the destinations stays unchanged. [The extraction proof](../verification/aeneas/LinkWindowSchedule.lean)
connects this result to the projected Rust loop and all live fields,
including forwarding entries. This assumes immutable inputs and that
the workers perform each specified copy once.

[Aeneas translates the byte accounting and cutoff](../verification/aeneas/LinkWindowBudget.lean)
directly from Rust, including both saturating operations. The minimum is
32 nonempty ranges and 4 MiB outside the holes. [The splitter proof](../verification/aeneas/LinkWindowSplit.lean)
covers both checked subtractions and both mutable slice splits for one
sorted, in-bounds range. It proves that the worker gets precisely its
range and later workers get its suffix. Returning any same-length
updates puts them back in those positions, preserving the gap in front.
[The full partition](../verification/LinkPatchPartition.lean) removes
empty contributions. For any permutation sorted by start, checking
adjacent ends suffices for pairwise separation. The counter used for
admission [measures the volume](../verification/aeneas/LinkWindowVolume.lean)
of the emitted stores, even if the total saturates. Each worker
[runs the projected copy](../verification/aeneas/LinkWindowLocal.lean)
against only its own borrow. [Successive splits and write-backs](../verification/aeneas/LinkWindowAssembly.lean)
preserve all gaps between contributions and the whole suffix.

[The execution theorem](../verification/aeneas/LinkWindowExecution.lean)
derives the complete output for any such ordering of a validated plan.
At the parallel branch a declined job returns the original buffer.
A qualifying job returns the serial file, also obtained by any
permutation of disjoint store pieces. [The outer-loop projection](../verification/aeneas/LinkWindowDriverControl.lean)
follows the normal control-flow graph, including the no-write exits and
both loops. It checks the arguments of all four closures, the slot and
file limits, the two cursor updates, and the association of each mutable
borrow with its patch. [The interpreted driver](../verification/aeneas/LinkWindowDriverApply.lean)
rejects mixed operations, extra slack and overlaps without any update.
[Eleven mutations](../verification/aeneas/LinkWindowDriverChecks.lean)
change conditions or operands, including the cursor and sort key.

For [predicted window programs](../verification/LinkPatchLaunch.lean),
the number of submitted jobs fits the host because every submitted
section owns at least one byte and destinations are disjoint.
[The combined result](../verification/aeneas/LinkWindowDecision.lean)
connects the translated Rust section decisions to the driver, the
mutable borrows and the serial file without a supplied plan. It assumes
the normal iterator, destructor, sort and Rayon contracts, immutable
inputs, available memory and the streaming copy primitive.

[Validation](../verification/LinkPatchValidate.lean) checks both file
limits, the reserved slot, the order and ends of the protected ranges,
and overlap after sorting the nonempty destinations. For ordinary
same-size edits, [the constructor proof](../verification/aeneas/LinkValidationAssembly.lean)
starts with the result of Rust's section decision and reads the offsets,
size and borrowed intervals from its actual `OutputPatch`.
[The validator projection](../verification/aeneas/LinkValidationDriver.lean)
checks the nested loops, the [Window path](../verification/aeneas/LinkValidationWindow.lean),
the sort and comparison callbacks, and return of the original operation
order. This path has no auxiliary writes, loader changes, build ID or
slot extension. It assumes successful preliminary guards.
[The direct theorem](../verification/aeneas/LinkValidationPlan.lean)
derives acceptance, disjointness and the unique commit effect from a
successful forecast and any grouping and enumeration of its admitted
Rust inputs. The destination and worker sorts can break ties independently.
[22 controls](../verification/aeneas/LinkValidationChecks.lean) change
operands and branches in the extracted program.

[The commit proof](../verification/aeneas/LinkMutationQueue.lean)
follows the caller of `parallel_windows` inside Rust's
`PatchImage::commit`. It checks the no-build-ID, equal-slot window
path. The [control projection](../verification/aeneas/LinkMutationStart.lean)
checks the empty return, optional spare release, staging failure and
successful submission of the same mapping and operations.
[Both loops](../verification/aeneas/LinkMutationIteration.lean)
distinguish an already handled window from one that still needs its
serial copy. The refill closure returns immediately at equal endpoints.
Both branches append the output and slot ranges to the dirty list.
The second loop skips windows. Closing the mapping precedes the
timestamp attempt, whose failure returns an error.

[The inner loop for selective copies](../verification/aeneas/LinkMutationGaps.lean)
checks that each call to `copy_streaming` reads the validated slice
and writes the corresponding subrange of the same map. The dirty
vector receives that destination before the next copy. Exhaustion
returns to the section loop after refill and both enclosing ranges.
Twelve additional controls cover the iterator, calls, ranges and
back edges. The byte copy itself, including the large x86 streaming
implementation, is a primitive of the model.

[For a successful mutation](../verification/aeneas/LinkMutationWrites.lean)
Lean derives the unique bytes, branch and ordered dirty ranges for
each permitted enumeration of the forecast. The range vector has
capacity for twice the number of operations plus one, using a bound of
twice the file size plus one on host arithmetic. The proof interprets
the extracted calls and branches, with ordinary drops, successful
allocation, stage, mapping, prefetch, vectors, iterators and time
services supplied by their contracts. [Fourteen controls](../verification/aeneas/LinkMutationChecks.lean)
perturb the actual operands and edges. The completion replay below connects
these writes to the [transaction protocol](link-transaction.md).

With `--parallel`, [the fixture](../verification/link_parallel_history.py)
links 65 live objects so the fast path has a worker pool. Each of 32
contributions holds a different unaligned relocated pointer between
two 65,537-byte runs. Edits and undo change all runs. The probe checks
the actual return from `parallel_windows` on both one and four workers,
the raw inputs, the protected ranges and the preceding publication.
It compares the complete files of the ordinary and instrumented runs.
Fresh Lean, cold Bald and both incremental files must contain every
expected byte at their respective addresses and execute all 32 calls.
Before invoking either native linker for each edit or undo,
[the forecast](../verification/LinkPatchBulk.lean) reads the previous
executable and the two object lists. It emits the complete candidate
file and a binary queue of raw contributions and protected intervals.
[Indexed lookup](../verification/LinkPatchIndexed.lean) avoids a list
scan per literal byte and provably computes the original field check.
[The comparison](../verification/LinkPatchQueue.lean) permits different
enumeration orders and proves preservation of the branch decision and
the entire file under a matching permutation. In this fixture it
accounts for 4,194,368 copied bytes and 32 retained addresses per edit.

The probe also checks the actual branch against the worker count and
operation list. Controls supply an incorrect branch, introduce an
overlap, truncate a protected range, change the predecessor and then
change both copies of the predecessor. A sixth control corrupts an
input byte hidden under a relocation. It passes the publication check
and fails the queue comparison.

[The cross-language frame history](link-unwind.md#frame-replacement-on-aarch64-and-risc-v)
uses the same observed stores to check replacements with retired FDEs
and in-place updates to RISC-V code.

### Validating selective copies

[The gap validator](../verification/LinkPatchGapValidation.lean)
allows independent source and destination offsets. For an equal-size
slot it succeeds exactly when the destination fits, the two sequences
advance without overlap, and each copy fits its file and section.
This includes empty intervals, a nonzero file offset and adjacent
copies. For unrelaxed comparisons with the same relative offsets, it
produces the corresponding slices of the original input file.

[The Rust control check](../verification/aeneas/LinkValidationGap.lean)
tracks the slot, file and mapping through the selective-copy arm.
It checks the operand and failure edge of each arithmetic operation,
both cursors across an arbitrary loop iteration, the absolute output
coordinates, input slice, vector and operation tag. As for windows,
the growth branch is outside the equal-slot case.
[31 controls](../verification/aeneas/LinkValidationGapChecks.lean)
change these operands, branches and return paths.

[The mixed plan](../verification/LinkPatchMixed.lean) keeps one
reservation per changed section. A window writes around relocation
fields. A gap operation uses the selected slices, with the entire
section retained as a witness of their origin. Its dirty list contains
each destination followed by the output and slot ranges.
[Permuting the plan](../verification/LinkPatchMixedProofs.lean)
preserves the disjoint reservations and the complete file. This also
holds for arbitrary permutations of the split writes. The eight-copy
limit gives at most ten dirty intervals per operation.

[The combined proof](../verification/aeneas/LinkValidationMixed.lean)
uses the [actual vector](../verification/aeneas/LinkDecisionPolicy.lean)
from the translated comparison. It proves that filtering the intervening
ranges preserves their order. The [constructor and validator](../verification/aeneas/LinkValidationGapAssembly.lean)
then agree on every coordinate, even when different source slices
contain the same bytes. For any grouping of the admitted files and any
permitted destination sort the proof derives the ordered operations,
validation success and forecast bytes. It allows unchanged, whole
window and selective decisions in the same invocation.

[The commit theorem](../verification/aeneas/LinkMutationBatch.lean)
checks every tag passed to the parallel driver. A single selective
operation makes it decline the whole batch before writing anything.
In that case all windows use their serial loop and the selective
operations copy their explicit slices. A pure window batch keeps
the original eligibility rule. The proof determines the actual
writes and dirty vector in both cases. Reserving twice the operation
count plus one may require further vector growth for selective
operations. Allocation success remains a service assumption.

[An empty patch](../verification/aeneas/LinkMutationDelivery.lean)
leaves the previous image intact. It bypasses staging, timestamp
changes and all workers. Publishing can still fail. A successful
publication forwards an empty dirty list to the digest service
when enabled. This case concerns a patch verdict with no remaining
operations. The distinct null verdict uses a separate cache path.

[The grouped replay](../verification/LinkPatchGroupedReceipt.lean)
adds one header per operation to the copy queue. The header records
the operation kind, destination extent and number of copies. The
checker accepts a permutation of whole operations and preserves copy
order within each one. [The receipt theorem](../verification/aeneas/LinkCandidateReceipt.lean)
lifts that permutation through skipped inputs, constructs a validator
enumeration and relates the recorded ranges and publication to its
unique effect. The forecast uses the old image, input pair and cache.
The measured order is only needed to check the resulting receipt.

[The mixed history](../verification/link_mixed_history.py) adds a
22-byte section with two relocated pointers to the 32 large copies.
Changing the literals at both ends selects two slices, leaving the
middle bytes intact. Holding this section fixed on the following edit
lets the large windows run in parallel. Undo takes the serial route
again. Each revision calls both pointers and checks the relevant
mapped bytes against a cold link and a fresh Lean image. The first
edit also runs the publication and recovery trials at one and four
workers. [Negative controls](../verification/link_mixed_controls.py)
change grouping, copy order, dirty ranges, worker selection and counts.

### From a patch offer to the next invocation

[Opening the patch](../verification/aeneas/LinkMutationOpen.lean)
connects the descriptor, shared map, header reader and validation
result to the fields of the image that enters commit. Failures here
return before mutation. [Linux staging](../verification/aeneas/LinkMutationStage.lean)
checks the lease, metadata eligibility, path reservation and guard.
A successful rename requires a moved-file check and tracking at the
working path. If no working path is available or the rename fails,
the patch tracks the opened file at the visible path.

[The patch verdict](../verification/aeneas/LinkMutationPublish.lean)
calls publish on success and forwards the dirty vector through both
Rust result combinators. A patch or publish error requests discard
and returns control to the full linker. Only success reaches the
optional digest update and the cache commit. [The proof](../verification/aeneas/LinkMutationRoute.lean)
distinguishes failure to enter the write loop from failure of the
timestamp or publication after mutation. [Twenty-one controls](../verification/aeneas/LinkMutationEntryChecks.lean)
alter operands or edges in these functions.

[The combined theorem](../verification/aeneas/LinkMutationVerified.lean)
uses a nonempty forecast, its checked encoding, an independently
placed fresh Lean link, and the [completion replay](../verification/LinkPatchReceipt.lean).
It gives the same live observations as the fresh link, the selected
worker branch, every dirty range in native order, the mapped and
published bytes, and the final name, identity and cache effects.
The four trials use a single executable and a dependency report.

| Conditions | Visible file after the command | Cache | Next link |
| --- | --- | --- | --- |
| Completion succeeds | New bytes on the original inode | Published | Null |
| Open reader blocks the lease, then the full link fails to write the report | Previous bytes on the original inode | Unchanged | Patch |
| Published patch, then the report fails | Absent | Both keys withdrawn | Full |
| Directory permissions prevent both rename and removal, then the report fails | New bytes on the original inode | Both keys withdrawn | Full after reverting the inputs |

[The trials](../verification/link_parallel_commit.py) run each case on
one and four workers with the ordinary and private linkers. A null link
follows every recovery. The permissions case runs where an unwritable
directory actually blocks creation. Eleven controls include changing
only the second range for a window, inventing a mapped result for a
lease refusal and corrupting one key after withdrawal.

[Settlement](../verification/LinkPatchSettlement.lean) also accounts for
a foreign file taking the name, a later sibling or commit failure, and
independent short writes to each cache key. The observed late failures
use full key writes. The receipt comparison checks that the native
queue is a permutation of the prediction. The direct proof above
derives this for the ordinary validator path. Both depend on the
extracted normal control paths and the contracts for file identity,
coherent mappings and successful system calls. The histories check the operating system's actual
responses on these runs. They assume no concurrent path substitution
between an identity check and the corresponding system call. They
make no guarantee about power loss or successful cleanup on every
error path.

## Reproduction and trust

Use the toolchain and executable temporary filesystem described in
[the certificate report](link-certificate.md#limits-and-reproduction).
With compiled Lean modules on `LEAN_PATH` and the default [history manifest](link-history.md#reproduction), run

```sh
export BALD_LEAN_BIN="$LEAN_PATH"
(cd verification && python3 ../scripts/compile-lean.py --deps \
    LinkGuardRuntimeProofs LinkHistoryNativeProofs LinkAdoption LinkAllocation LinkFold \
    LinkDiscovery LinkByteScan RelrObjects --exe LinkClosureReplay --exe LinkGuardReplay \
    --exe LinkGuardRuntimeReplay --exe LinkReplay --exe LinkObservedReplay --exe LinkPatchForecast \
    --exe LinkReferenceMain --exe LinkHistoryArchReplay --exe LinkHistoryFrameReplay)
TMPDIR=/dev/shm python3 verification/link_observed.py --linker target/debug/bald-elf --baseline "$work/links"
```

The image suite also runs the parallel history. To include it here,
build the forecast and replay and add `--parallel` to the command
above.

```sh
(cd verification && python3 ../scripts/compile-lean.py --deps LinkPatchProofs --exe LinkParallelReplay --exe LinkPatchBulk --exe LinkPatchReceiptReplay)
```

These observations concern this test build. The inserted I/O, extra
allocations, build flags and code layout can affect timing or scheduling.
The correspondence of the observation sites to production calls, the
compiler, Cargo artifact selection, stable file contents during capture
and faithful transport of records remain assumptions. A passing replay
does not establish that an uninstrumented executable takes the same
route on every machine.
