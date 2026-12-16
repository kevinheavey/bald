# COMDAT ownership and discard masks

[LinkComdat.discarded_mask](../verification/LinkComdat.lean) relates a
file's discard bit to the predicate used to remove definitions in the
[link replay](../verification/LinkHistoryAudit.lean). The input consists of
ordinary COMDAT groups in effective load order after archive extraction.
A group loses exactly when an earlier group had the same signature. A
section is discarded if any losing group lists it.

## From Rust to Lean

[The generator](../verification/link_comdat_mir.py) compiles the production
[dedup_comdats](../crates/bald-resolve-comdat/src/discard.rs) and
[same_name](../crates/bald-resolve-types/src/lib.rs) to text MIR. It follows
the group flag and occupied or vacant entry paths to the next group,
recording skip, insert or append to the losing list. It extracts the
comparison on confirmation and length, the member bound, initial mask
value and stored bit. The remaining basic blocks of `dedup_comdats`
and its closures are pinned by a digest after normalizing closure source
locations. Changes outside the supported operands require review.

[The translation](../verification/LinkComdatMir.lean) supplies the decisions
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
  losing members. The file-qualified section ID is `file * 65536 + index`.
  For every section, the resulting bit agrees with serial membership.
  An absent mask represents all false bits.
* `discarded_mask` specializes that result to selected objects. Replay
  uses an injective encoding of interned names and a serial scan. It
  does not need to reproduce the production hashes. `step_eq` composes
  this scan with the [binding and repair proofs](link-binding-mir.md)
  for acceptance, cache misses, refreshed cache rows, patch and fresh
  construction. It preserves the route and entire next state.

## Boundary

The Rust correspondence relies on the translator, rustc, the reviewed
control flow, scalar representations and normal library semantics. In
particular it assumes hash table lookup agrees with membership, the
file order and per-shard slices give the stable streams above, and
partitioning the sorted losing rows visits exactly a file's own entries.
The proof does not verify metadata construction, collision freedom for
a concrete hash function, sorting, parallel execution, allocation or
discarded byte totals. Legacy linkonce groups and extra sections dropped
through `SHF_LINK_ORDER` are outside the certificate.

## Checks

Run `python3 verification/link_comdat_mir.py --check` with the pinned
Rust toolchain and Lean 4.12. The [native probe](../verification/link_comdat_probe.rs)
calls the production parallel implementation. The [Lean probe](../verification/link_comdat_probe.lean)
compares the masks or refusal for four groups in two files, with six
descriptors per group and both file orders. Descriptors vary confirmation,
length, shard, group flag and member bounds. The same 2,592 cases run
against each of three changed Rust implementations and their translations,
inverting the group test, changing the length comparison or clearing a
discard bit. Six unsupported MIR edits must be rejected. These finite
checks exercise assumptions at the Rust boundary. Run
`scripts/check-relr-proof.sh --images` for the proofs and image replay.
