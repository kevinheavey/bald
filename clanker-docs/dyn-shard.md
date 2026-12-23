# Parallel packing and sharded merge tables

The [ordinary bin](dyn-merge.md) calculation changes when a nonrelocatable
link reaches the parallel section threshold. A separate path pools
mergeable fragments by output name and content shard.

## File chunks

[DynShard](../verification/DynShard.lean) first packs each file from
relative offset zero. The maximum alignment of a chunk determines its
base. For example, when the preceding file ends at offset 5 and the
next one begins with a byte followed by a four-byte-aligned claim, one
chunk of both would put the byte at 8 and leave a gap that no reference linker
leaves. `runs` therefore starts another chunk at each claim that is stricter
than the first of the current one, as `pack_section` in
[the classifier](../crates/bald-layout-bin-classify/src/lib.rs) does. The byte stays at 5.

* `runs_exact` shows that no claim is lost or moved to another place in the order.
  `flat` proves that the runs of all files get exactly the addresses of flat
  packing, also with incremental reservations. So large links leave no other gaps than small ones.
* `boundary` proves that each base is the least permitted offset.
  `file` and `bounded` show that rebasing preserves alignment, bounds
  and pairwise separation, including incremental slot reservations.
* `exact_order` recovers the concatenated input claims with their
  multiplicities. `schedule` preserves multiplicity and separation under
  every permutation of the already assigned writes. It assumes each
  assigned write is performed once.
* `fits` requires valid power-of-two alignments, checked 64-bit cursor
  arithmetic and 32-bit file-relative offsets. It applies to the
  contributions of one output bin in established file order.

## Pooling

[DynShardPool](../verification/DynShardPool.lean) takes the records for
one output name in scan order. A shard can reuse a previous owner only
if its bytes match and its local offset satisfies the incoming alignment.
A miss appends padding and a new owner. Each nonempty shard is then
aligned to the maximum alignment of its records and appended in shard
order. Empty shards consume no space.

* `stable_groups` proves that splitting the input into contiguous groups
  and concatenating their shard runs preserves each shard's order.
  `partition` proves the runs cover every occurrence exactly once.
* `probe_hit` connects the occupied-slot branch of the exact build to
  the reuse test. `collision` rejects different bytes even with equal
  tags. The fast build needs the additional condition below.
* `reuse` characterizes aliasing. `local_pool`, `paste` and `complete`
  prove exact occurrence counts and recovery of every fragment's bytes
  at its aligned output offset, with a retained owner at that offset.
  The proof allows an arbitrary existing output prefix and positive shard
  count. It assumes no collision bound.
* `decode` proves the local result fits 32 bits and recovers offset and
  ownership separately. `expandable` derives the required 31-bit offset
  bound for nonempty fragments from a shard size at most 2 GiB.

## Linear probing across growth

[DynProbe](../verification/DynProbe.lean) models the direct table as a
circular list of optional entries. Each query starts at its home bucket
and stops at the first empty slot. The key invariant, `Valid`, states
that the reachable occupied run contains exactly the insertion history
for that tag in order. No entries for that tag lurk beyond the first gap.
Entries for unrelated tags can be interleaved in any order.

* `insert` preserves this invariant when placing an owner in the first
  gap. For other tags the visible run may grow, but all their entries
  were already visible. `first` reduces the occupied-slot comparison along this
  walk to the first compatible owner in the current insertion order.
* `gap_order` proves that cutting the walk at an empty slot preserves
  every tag's order. `growth` rebuilds into twice the capacity, inserting
  the encountered entries one by one. `wrapped_priority` gives a checked
  counterexample to walking the old storage from slot zero. Copies at
  offsets 1 and 8 occupy slots 15 and 0. An alignment-one lookup
  originally picks 1. Walking from zero before reinsertion selects 8.
* `ready` establishes space and the invariant for arbitrary histories
  from any empty capacity at least 16, growing on a miss at the two-thirds
  threshold. `mask` justifies bit masking for power-of-two capacities.
  `history` and `recovery` prove exact first-match selection, alignment
  and byte recovery after any number of growths. The tag is any function
  of the bytes, including a constant function.

## Production order and hash matches

The [production table](../crates/bald-layout-bin-merge-core/src/long_table.rs)
scans the old storage from slot zero during growth. It uses 24-byte
slots and a separate occupancy bitmap. Probes compare two 64-bit words,
length and alignment. They never read either fragment's bytes. The first word
is a hash. The second is a hash whose low 11 bits hold the length, or 2,047 for
anything longer (`FragScan::identity`), so 117 bits of hash separate two
fragments of one length.

[DynPhysicalProbe](../verification/DynPhysicalProbe.lean) models this
walk, including the change of order when a cluster crosses slot zero.
`rows` and `rebuilt` show that rehashing preserves all eligible owners.
`selection` proves that probing picks the first eligible owner in the
current order. `miss` characterizes absence of an eligible match.
`production` proves recovery of every input occurrence in order at an
aligned offset backed by the requested bytes, through any number of
growths. It does not require selecting the earliest inserted copy.

The production theorem assumes deterministic hashes and requires
matching hash pairs and lengths to identify equal bytes among fragments
offered to this table. [DynFastProbe](../verification/DynFastProbe.lean)
gives a more local check. Even with arbitrary collisions a miss is safe.
For any fixed table, `choose` and `exact_iff` prove that a fast hit agrees
with exact probing if and only if that owner's bytes match. `repair`
proves that repeating the search with exact comparison on a mismatch
recovers the exact result. `doubleCollision` gives a counterexample to
unconditional agreement using two different one-byte inputs and constant
hash functions. The usual linker runs neither a check nor a repair.

The [reference table](../verification/dyn_shard_exact.rs) checks borrowed
bytes and starts rehashing at a gap to preserve insertion priority.
`audit`, `replay` and `stable_history` relate checked and unchecked
probing with this gap-first order. The reference table lives only in
the verification workspace. A different choice between multiple valid
copies can change symbol offsets. A whole-image difference therefore
needs investigation even when each choice is individually sound.

## Occupancy

[DynProbeBits](../verification/DynProbeBits.lean) models payloads and
64-bit words separately. The mask test is equivalent to testing the
selected bit. Setting that bit preserves all other bits and the word
bound. After arbitrary writes a set bit exposes exactly its assigned
entry. Copying occupied cells into a fresh table preserves the invariant.
This abstracts away the initialized contents of empty slots.

## Production checks

Run `scripts/check-aeneas.sh /path/to/aeneas` with the [pinned fork](aeneas.md).
[Functional proofs](../verification/aeneas/DynShardRefines.lean) check
`shard_of` for positive shard counts and `dedup_result` including
`DEDUP_OWNED` for offsets below 2³¹. The
[lookup proofs](../verification/aeneas/control/ShardGuards.lean) recover
the two occupied-slot decisions from typed operands and normal control
flow. They use the same [predicates](../verification/DynShardMir.lean)
as the standalone proofs. [Path checks](../verification/aeneas/control/ShardPaths.lean)
follow each probe and growth loop through one iteration. They check that
`assume_init_ref` is on the occupied path and that a slot write precedes
the bitmap update. The checks reject 19 reversed switches and 42 changed
operands. The Rust initialization invariant remains a review obligation.

[The Rust probe](../verification/dyn_shard_probe.rs) records 1,788
decisions per configuration, including 596 operations with identical
hash pairs. [Lean](../verification/DynShardReplay.lean) compares offsets,
ownership flags and cursors. For the forced collisions it models the
production aliases and counts wrong bytes. The reference must agree with
the byte-based pool. An additional test forces wrapped growth and checks
the distinct expected offsets 8 and 1 against both implementations.

The native suite covers 16 GNU and LLD shared links on one and four
workers. Excluded filler crosses 8,192 input sections. Repeated debug
strings cross 65,536 fragments and 8 MiB separately. The checker reads
input and output ELF sections, checks whole payloads and 3,936 symbol
addresses, and rejects 32 changed payloads. With a reference linker it
also requires byte-for-byte agreement on these complete images.

Run `scripts/check-relr-proof.sh --dynamic` for the dynamic suite. For
targeted replay, compile `DynShardMir`, `DynShard` and `DynShardPool` after `DynMerge`
and `DynPlace`, then `DynProbe`, `DynFastProbe`, `DynProbeBits` and
`DynPhysicalProbe`. Replay also imports `DynFlowInput`. With the
modules on `LEAN_PATH`, run from the checkout.

```sh
cargo build --locked --no-default-features -p bald-elf
python3 verification/dyn_shard_native.py --linker target/debug/bald-elf --build-exact
```

The harness copies the crates into a temporary workspace and substitutes
only the reference table there. The standalone command above needs
space under `TMPDIR` for a separate Cargo build. Use `--exact-linker PATH`
to supply a prebuilt reference. Omitting both options still runs both
Rust probes and checks the production images against Lean.

The proof script supplies `BALD_ELF_ARTIFACTS` from the same run's Linux
build without default features. Both native probes use their respective Cargo workspaces. For the reference executable,
the [private builder](../verification/link_observed_build.py) recompiles
`bald-layout-bin-merge-core` from the substituted sources and rebuilds
its transitive callers through `bald-elf`. It reads the remaining libraries
from the production build. On `7419adef88` the 67 rebuilt crates matched
the reverse dependencies in `cargo tree -p bald-elf --no-default-features
-e normal`, including the changed crate. Disabling hits in the temporary
reference table caused the one-worker LLD image comparison to fail.

## Scope

The proof starts with classified file chunks or partitionable fragment
records. It assumes that equal input bytes hash consistently and that the
ordinary Swiss table supplies an eligible representative if present.
The executable model picks the first eligible owner. Rust's ordinary hash table can
choose another eligible copy if multiple alignments forced duplicates.
The proof checks arbitrary natural byte values and positions. Production
still needs its size limits, valid source ranges and storage lifetimes.
The compiler, Charon, Aeneas and the meanings assigned to field loads
and equality calls are trusted. The direct growth proof models the Rust loop and
uses optional entries. The bitmap argument is separate. Detailed Rust
indexing, allocation and machine overflow checks,
scan and cache construction, unsafe parallel writes, GC compaction,
lazy table construction and synchronization are outside the unbounded
equivalence. Native observations are finite checks of the complete link.
