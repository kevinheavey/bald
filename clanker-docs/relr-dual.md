# Mixed RELR and RELA histories

[Strategy.publication](../verification/RelrDualStrategy.lean) allows
the replacement linker model to choose between rebuilding the explicit
table and compacting it in place on each edit. The policy can inspect
every byte of the current file before choosing. Every permitted policy
produces the same decisions, relocation sites, visit counts and loaded
words. This holds for arbitrary finite histories, worker schedules, load
biases and permutations of the combined relocation operations.

**The files can differ.** Suppose six explicit rows survive the last
link and the first two go away. A rebuild retains rows 3, 4, 5 and 6 in
order. Compaction fills the first two holes from the end, producing
6, 5, 3 and 4. A later edit may remove row 5, switch a target to RELR,
or move the tables over each other's old locations. The proof relates
the different physical histories through the packed state and a
permutation of the explicit rows. This relation also preserves the
decision on every subsequent edit.

## Starting conditions

* ELF64 little-endian with the four existing dynamic values DT_RELR,
  DT_RELRSZ, DT_RELA and DT_RELASZ. Both tables may be empty. The
  [parser proof](relr-parsed.md) gives the starting layout and checkpoint
  for strict accepted x86-64 images with both tables. The strategy
  theorem also requires DT_RELACOUNT to be absent or to count all
  the relative rows in the explicit table.
* The mixed loader supports symbol-free relative relocations. Each
  explicit record occupies 24 bytes, with r_info equal to 8 and a
  full-width two's-complement addend. Application words are disjoint,
  mapped and file-backed. They may be unaligned.
* Segment metadata, the dynamic region and the universe of valid
  application slots stay fixed. Each request must reserve two
  nonoverlapping mapped ranges clear of that region and those slots.
  The ranges may cover obsolete bytes of either table.
* A patch removes addresses from both old tables using the same
  predicate. Incoming even-addressed relative records are packed.
  The last addend wins at a repeated packed site. Odd-addressed rows
  keep explicit addends. The model also accepts a separate list of
  explicit rows for placements and migrations between formats.
  Removing a relocation does not erase its former word.

[Screening](../verification/RelrDualCodec.lean) excludes unsupported
record kinds, overfull explicit tables, repeated explicit destinations,
collisions between tables, unrepresentable values and unknown fields.
These are model checks. The proof does not imply that the Rust linker
rejects every input violating a layout invariant. The optional reuse
test checks a live extent and its bytes against the decoded rows.
Choosing a rebuild is always possible when the model cannot reuse
the table.

## Proof structure

1. [Disk](../verification/RelrDualDisk.lean) scans dynamic keys from the
   beginning and translates each value through PT_LOAD. It derives the
   separation of value slots from the distinct keys, proves that
   publication preserves the keys, and shows the second table cannot
   clobber the first table or the application words.
2. [History](../verification/RelrDualHistory.lean) proves a logical
   forecast from the starting plan, independent of the physical read
   and store decisions. A refusal at either stage leaves an empty
   queue, even after computing all packed writes. The normalized writer
   publishes the tags before each table. Its complete per-byte event
   history agrees with the forecast for every allowed scheduler. Each
   prefix is a new checkpoint.
3. [Rebuild](../verification/RelrDualWriter.lean) follows the full
   writer's payload-first RELA order and handles the optional
   DT_RELACOUNT write. The proof shows why the order change preserves
   readback and proves the count stays accurate. The forecast here
   includes the count-slot bytes.
4. [Compaction](../verification/RelrDualCompact.lean) proves exact
   sparse destinations, supplied records and final length. The new
   relative length is the number of survivors plus the number of new
   relative rows. Holes below that cutoff take incoming rows first.
   Any unfilled holes take surviving rows from the discarded suffix
   in reverse order. Surplus incoming rows extend the old table. The
   proof shows that the donor count is exact and that no incoming
   record has to be written beyond the live prefix.
5. [Scatter](../verification/RelrDualScatter.lean) realizes that order
   with individual 24-byte writes. A contiguous nonrelative suffix may
   follow. The permutation and byte proofs here allow arbitrary rows,
   including duplicate values. They preserve the order of surviving
   nonrelatives and append new nonrelatives in order. They also prove
   the writes stay in bounds and all exterior bytes survive.
6. [In-place publication](../verification/RelrDualInPlace.lean) rejoins
   this result to the mixed relative-only model. It proves prior packed
   writes preserve the old rows needed for compaction. The sparse
   writer changes the size and count without touching the address tag.
   The published image is a valid checkpoint with the permuted rows.
7. [Loading](../verification/RelrDualLoad.lean) reopens both tables at
   virtual addresses. At each operation RELR reads the then-current word
   and RELA uses its explicit addend. The proof gives the exact eight
   output bytes, value and visit count at every live site, and a frame
   for all other bytes. Every operation order gives the same entire
   mapped memory for a given published file.

[Rust.publication](../verification/RelrDualRust.lean) specializes the
strategy result to incremental patches meeting the Rust size conditions.
It runs the translated RELR transaction and full RELA writer. When reusing the
explicit table, it retains the entire RELR write prefix from that
transaction and replaces only the RELA rebuild suffix. The proof counts
the actual nonempty writes, including the case where the explicit table
shrinks to zero. [The translated sparse writer](relr-sparse.md) now
supplies the in-place queue. Its proof compares the iterator passes
with the independent compaction model.

These are proofs about executable Lean definitions. The
[corresponding Rust checks](relr-mixed-replay.md) exercise production row
handling, classification, writes and compaction. Unbounded equivalence
of every Rust loop, allocation, parallel execution and operating system
publication remain open. The mixed history theorem excludes symbol
resolution, nonrelative loader semantics, dynamic-key creation and
unrelated changes to the segment layout.

## Running the checks

Run `scripts/check-relr-proof.sh` with Lean 4.36.0 and the workspace
Rust toolchain. [The executable fixture](../verification/RelrDualExamples.lean)
runs the translated patch logic with two mapped regions and a dynamic
directory. Six edits include growth, shrinkage, shifts in row order,
addend changes,
two late refusals, migration between implicit and explicit addends and
a final swap of the table destinations. It checks all eight choices
across the first three eligible writes, plus the case with no count
tag. It reloads in reverse operation order at three biases including
the maximum 64-bit value.
