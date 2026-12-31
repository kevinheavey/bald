# COMDAT ownership and discard masks

[LinkComdat.discarded_mask](../verification/LinkComdat.lean) relates a
file's discard bit to the predicate used to remove definitions in the
[link replay](../verification/LinkHistoryAudit.lean). The input consists of
ordinary COMDAT groups in effective load order after archive extraction.
A group loses exactly when an earlier group had the same signature. A
section is discarded if any losing group lists it.

## From Rust to Lean

[Aeneas](../scripts/check-aeneas.sh) translates the production
[same_name](../crates/bald-resolve-types/src/lib.rs) comparator.
[Lean](../verification/aeneas/LinkComdatRefines.lean) proves agreement
on arbitrary confirmation and length values within one shard.
[ComdatWalk](../verification/aeneas/ComdatWalk.lean) proves the shipped loops.

* In one shard, `walk_exact` shows that `walk_shard` lists exactly the COMDAT groups
  whose hash and length an earlier group of the walk had, in the order of the walk,
  with their bytes. The walk follows the load order that it is given.
* For shards sorted by file, `mask_advance` covers both a fresh binary search and
  continuing at the first possible group of the current file. After success every
  cursor points to the first group of a later file or the end of its shard.
* Projecting the result for this file, `mask_exact` shows that `file_mask` marks
  exactly the members of the groups the file lost in any shard, and fails if a
  member is outside the file. It counts the dropped bytes if they are known for
  every such group.

[discarded_exact](../verification/aeneas/ComdatOwners.lean) joins them for 16 shards:
the mask of a file marks a section exactly if the reference linker
[discards](../verification/LinkResolve.lean) it. It assumes that Bald gives two groups the
same shard, hash and length exactly if their signatures are equal, that the parser lists
the groups of each shard in file order (`Indexed` in
[BaldStage](../verification/aeneas/BaldStage.lean)), and that each shard's losers are some
order of what its walk returned. The groups are ordinary COMDAT groups. Legacy
`.gnu.linkonce` sections are not included.

The order of the walk comes from `group_files` in
[bald-resolve-load-order](../crates/bald-resolve-load-order/src/lib.rs). It gives a rank to
each file with section groups, either from the load order of all files or only from that of
extracted archive members. The files with a rank share their places, the first going to the
lowest rank, and the others stay. Files with one rank keep the order of the command
([group_files_ordered](../verification/aeneas/GroupTurns.lean)).

* `group_turns`: files with COMDAT groups come in the order in which the reference loads
  them, if the ranks are right where they can decide a winner (`InOrder` in
  [BaldStage](../verification/aeneas/BaldStage.lean)).
* [competing_turns](../verification/aeneas/TurnGroups.lean): so the groups that compete in
  the reference are those of Bald's files, one file after the other.

[discards_exact](../verification/aeneas/BindDiscards.lean) joins the walk, this order, the
[parser](../verification/aeneas/ParseReads.lean) and the edits of the reference for a whole
link: Bald's mask marks a section with contents exactly if the reference drops it. It assumes
that a COMDAT group lists only sections with contents and their relocation tables, that no
signature has a symbol version, and that signatures with one hash and length are equal.

`InOrder` says that no file with groups that the command names follows an extracted member,
unless all files have ranks. This is for any member. One with an ordinary group takes part in
the exchange of places too, so it could move the copy of a later member ahead of that file.
`needed` in the same crate looks for such a file before the link starts.

If the parser's tables are in range, neither loop panics. The hash table is
modelled as the list of signatures it holds, and the prefetch cursor does
nothing. [Control checks](../verification/aeneas/control/Selection.lean) compare the
normal branches in [dedup_comdats](../crates/bald-resolve-comdat/src/lib.rs)
and its callbacks with that model and with the calls of the two loops. They
also check the key fields and reject reversed branches. One scope queues a
job for every shard ahead of the caller's other work. The checks follow
each shard's number and losers to its own slot, and the slots to `discards`,
which fills the masks. Each batch starts with a fresh search. The checks
follow the saved indices through the call and check that only a success
allows the next file to resume. After an error or a gap, every shard must
search again. The digest covers the selected programs and their operands.

[The contract](../verification/LinkComdatMir.lean) supplies the decisions
for the following proofs over arbitrary lists.

* `scan_exact` relates the insertion and losing actions to the serial
  [first-owner rule](../verification/LinkResolve.lean). The tuple of shard,
  confirmation and signature length must distinguish signature names
  present in this link. This condition allows hash collisions in general.
* `shard_union` and `losing_union` show why stable partition by shard
  preserves membership of the losing set. `paint_exact` handles the
  mask writes for one file and returns failure exactly when a losing
  member is out of range.
* `mask_exact` combines all shards for a file, allowing any permutation
  of a shard's losing rows. It requires shard indices in range and valid
  losing members. The [file-qualified section ID](../verification/LinkIndex.lean)
  is `index + 2^33 * file`. The low 32 bits suffice for a physical ELF
  section number. The extra bit keeps reserved symbol values distinct.
  For every section, the resulting bit agrees with serial membership.
  An absent mask represents all false bits.
* `discarded_mask` specializes that result to selected objects. Replay
  uses an injective encoding of interned names and a serial scan. It
  does not need to reproduce the production hashes. `step_eq` composes
  this scan with the [binding and repair proofs](link-binding-mir.md)
  for acceptance, cache misses, refreshed cache rows, patch and fresh
  construction. It preserves the route and entire next state.

## Section GC in the reference linker

The [reference linker](link-reference.md) checks that members carry
`SHF_GROUP`, belong to exactly one group and follow their group header.
It selects groups before walking live references. A live member also
retains the other members of the selected group. That can make the
target of another member's relocation live even when the entry point
has no direct reference to either section.
[The differential cases](../verification/link_reference.py) exercise
two competing groups in both input orders with code, read-only data,
writable data and BSS, and an unrelated dead group. They also exercise
duplicate, orphan and unflagged members.

## Boundary

The Rust correspondence relies on Aeneas, Charon, rustc, the reviewed
control flow, scalar representations and normal library semantics. In
particular it assumes hash table lookup agrees with membership, the
file order and per-shard slices give the stable streams above, and
sorting the losing rows keeps them. ComdatWalk proves that a file visits
exactly its own entries of sorted rows.
The proof does not verify metadata construction, collision freedom for
a concrete hash function, sorting, parallel execution, allocation or
discarded byte totals. Legacy linkonce groups and extra sections dropped
through `SHF_LINK_ORDER` are outside the certificate.

## Checks

Run `scripts/check-aeneas.sh PATH_TO_BUILT_FORK` for the Rust correspondence.
Run `python3 verification/link_comdat.py` with the pinned
Rust toolchain and Lean 4.36.0. The [native probe](../verification/link_comdat_probe.rs)
calls the production parallel implementation. The [Lean probe](../verification/LinkComdatProbe.lean)
compares the masks or refusal for four groups in two files, with six
descriptors per group and both file orders. Descriptors vary confirmation,
length, shard, group flag and member bounds. The same 2,592 cases run
against three Rust mutations with the original Lean expectation,
inverting the group test, changing the length comparison or clearing a
discard bit. These finite
checks exercise assumptions at the Rust boundary. Run
`scripts/check-relr-proof.sh --images` for the proofs and image replay.
