# Archive selection, queue arbitration and parallel publication

For GNU index validation, thin and nested archives, see [archive preparation](dyn-thin.md) and [ordered extraction and restart](dyn-restart.md).

## From inputs to the final symbol table

[DynArchive](../verification/DynArchive.lean) models an ordered list of
input occurrences. Each has an ordinal, group rank, archive start,
eagerness bit and list of global symbol events. Regular objects and
whole archives enter eagerly. Forced roots start as strong demands.

The `transition` proof checks all 32 combinations of the production flag
bits and all six symbol classes. A weak undefined symbol by itself never
extracts a member. A later strong demand can grow the undefined list.
A COMMON after a weak reference has a different growth rule. A strong
data definition can upgrade COMMON when enabled. LLD also allows a
function provider under `--fortran-common`, respecting the late COMMON
boundary. The proof distinguishes rescanning a single archive's map
from returning to a previous archive on the next group pass. Outside a
group, an earlier GNU provider stays closed. LLD keeps earlier providers
available for ordinary references.

For any finite list with distinct u32 ordinals, `exact_trace` identifies
the unique result whose every pull has a live demand or eager input and
wins the modeled scan order. `partition` and `no_repeat` account for
chosen and remaining occurrences. No eligible occurrence remains.
`serial` characterizes the production queue gate. `offer` specializes it
to the model of plain and COMMON demands.

[DynArchiveInput](../verification/DynArchiveInput.lean) proves contiguous
archive record coverage, bounded extraction and physical symbol lookup
for the parsed global suffix. `verified` constructs the unique pull trace
for an accepted occurrence list and linked ELF file. It proves selected
membership agrees with the set of global marker names in the output.
Each test object contributes its own unique global symbol. The checker
requires these markers to be distinct, retained and unstripped.

[The replay](../verification/DynArchiveReplay.lean) reads ELF64
little-endian x86-64 objects, short-name GNU ar members, command options,
the output file, and Bald's trace and extraction report. It derives the
demands from member contents, without trusting the report to predict
membership. [The matrix](../verification/dyn_archive_native.py) uses
all 24 permutations of a four-member cycle and of four separate archive
providers. It includes closed and grouped GNU inputs, LLD backward
references, multiple passes, map sweeps, weak and common competition,
forced symbols, whole archives, static executables and shared outputs.
The 191 links matched 571 reported extraction reasons, with 220 modeled
revisits. Every link also rejects a changed marker in physical output,
a removed marker and duplicated observations.

## Production control flow

[Aeneas](aeneas.md) translates the Rust flag updates, scan key, visit and
sweep. [DynArchiveFlags](../verification/aeneas/DynArchiveFlags.lean)
proves both the new byte and the growth signal for every flag byte and
reference kind. [DynArchiveOrder](../verification/aeneas/DynArchiveOrder.lean)
proves the class and input ordinal, pass number and sweep number given
the table entries and representable counters. The LLD fast path needs no
table entries. [ArchivePaths](../verification/aeneas/control/ArchivePaths.lean)
also checks the pass gate and the decision and destination of the live-bit
store in `serial_step`.

[A compiled probe](../verification/dyn_archive_probe.rs) compares the
160 flag transitions of Bald's Event enum and 288 scan-order cases
including movement near the u32 counter limit.

[ArchiveQueue](../verification/aeneas/control/ArchiveQueue.lean) checks the
surrounding Rust branches for regular and merged definitions, seed
retention, the speculative filter and claim arbitration. The checks
reverse individual successors and vary the outcomes of lookups.

[DynArchiveQueue](../verification/DynArchiveQueue.lean)
proves the following properties.

* `visibility` and `seed_filter` characterize regular versus merged lookup,
  held libraries, expression rows, reopened COMMON and DSO shadowing.
  `seed_merge` proves that per-file filtering and ordered concatenation
  preserve the same entries and causes as filtering a single stream.
* `admission` derives permission from the current owner, previous claim
  kind, first provider and upgrade status. `gate` combines it with
  settlement, prior strong definitions, visibility and liveness.
* `segment` shows snapshot filtering followed by in-order claim
  arbitration yields the serial accepted rows. It requires a segment
  without COMMON upgrades and stable per-row settlement decisions.
  `ordinary` discharges this stability requirement for all non-late,
  non-expression plain references, even if the worker and serial
  definition tables differ. `fresh` and `one_claim` exclude already
  live members and duplicate claims.
  `filtered_references` proves that pruning by the earliest definer
  suppresses exactly references provided by the same or earlier members,
  in arbitrary worker order.
* `workers` and `no_loss` prove invariance under permutations of atomic
  publication events and the exact lower-bound characterization of the
  final strength on every key. `split_store_loss` checks a counterexample
  for the earlier split load and store.

## Production change

A speculative segment deduplicates claimed members. Two distinct members
can still define a third name. If both workers read an empty definition,
the worker publishing a weak definition can overwrite another worker's
real definition with a separate conditional store. A subsequent replay
may correct the outcome. There is no guarantee the intermediate table
preserves the strongest definition under that implementation.

[Speculative workers](../crates/bald-resolve-extract-speculate/src/lib.rs)
now call [a shared publication walk](../crates/bald-resolve-extract-symbols/src/lib.rs)
for each entry and its default alias. Weak and COMMON writers use an
atomic maximum. A strong writer can only publish Real, the greatest
state. It uses the existing relaxed load and conditional store.
`real_publication` proves this implements the same maximum when the
observed value is at most the current value and both are valid states.
This relies on per-location atomic coherence and the absence of resets
during a segment. Ordered serial paths keep the single-writer walk.
[DynArchiveState](../verification/aeneas/DynArchiveState.lean) checks all
four discriminants and proves that Real is greatest.
[ArchivePublication](../verification/aeneas/control/ArchivePublication.lean)
checks the worker call, the shared-mode argument, alias paths, ordering,
comparisons and atomic operands. Negative controls exchange successors,
change the shared-mode argument and replace atomic maxima with stores.
[The Rust regression](../crates/bald-resolve-extract-drain/tests/equivalence.rs)
checks the final definition table as well as extraction order and causes.
It includes 1,024 distinct member claims with 512 shared secondary names.
This is a constructed interleaving and a regression test for the
publication contract. No particular failed user link is assumed.

## Remaining assumptions

The proof models successful member parsing, exact symbol identities,
normal representable counters, ordered worker collection and per-key
atomic modification order. The script-expanded rank stream, lookup and
shadow tables, conditional definitions, duplicate-name metadata, visibility
facts and member summaries are inputs to the relevant stages. The finite
replay accepts ordinary short names, an initial GNU index and the specified
symbol classes. The member scanner skips the index payload. The driver
and report parser are executable checks. The proof does not establish
equivalence of all preparatory Rust data structures, speculative conflict
restart and worker scheduling, or all scripts, DSO, LTO, thin archive,
alias and repeated archive combinations. The checks rely on rustc,
Charon, Aeneas, the standard-library contracts and the interpretation
of call and lookup results in the control checks.

## Reproduction

Compile DynArchiveMir, DynArchive and DynArchiveQueueMir then
DynArchiveQueue. DynArchiveInput also requires DynFlowInput. With the
compiled modules on LEAN_PATH, run the following in the repository.

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_archive_native.py --linker target/debug/bald-elf
cargo test --locked -p bald-resolve-extract-drain --test equivalence
```
