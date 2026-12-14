# Compiling source fields into replacement edits

A new object revision says which slots should be constants and which should
be pointers. A replacement needs a retirement predicate, a list of incoming
records and reservations for the two tables. The Lean planner constructs
the first two inputs and checks whether the supplied reservations suffice.

[The full planner](../verification/RelrSourceEdit.lean) retires all old
relocations and sends each nonconstant field to the normal routing logic.
Every record has symbol zero and the relative relocation kind. Even
addresses go into RELR and odd ones into RELA, regardless of how the
source represented the pointer. The order of fields need not match their
order in the output file.

[The delta planner](../verification/RelrSourceEditDelta.lean) instead
keeps a packed site if its stored word already has the right addend, and
an explicit row if its address and addend both match. Everything else
is retired. Each missing or changed pointer enters once, in source order.
The comparison uses the current logical image. A refused attempt leaves
that image and all later retention decisions unchanged.

For example, suppose a packed pointer has addend 20 and an odd explicit
pointer has addend 50. The next revision changes the first addend to 21
and keeps the second pointer. The delta contains one record and one
addend store. The explicit row survives. Repeating the revision produces
no incoming records. The replacement can still write table bytes and tags.

## What Lean proves

* `SourceEdit.admission` and `Delta.admission` give the full outcome.
  A present, readable old RELR table and enough space in both reservations
  are necessary and sufficient for a successful logical update under
  the source and checkpoint conditions below. Required bytes are eight
  times the number of canonical packed words and 24 times the number of
  explicit rows. An unreadable old cursor, a missing table and either
  capacity failure have distinct report rules.
* `Delta.same` and `Delta.actions` relate both planners after an attempt.
  They give the same packed entries, underlying words, presence flag and
  relocation actions up to permutation. The internal order of the site
  lists and the physical order of RELA rows can differ.
* [`signature_iff` and `Delta.signature_iff`](../verification/RelrSourceEditOptimal.lean)
  characterize the exact remaining payload obligation. After a successful
  update, the source observations agree at all requested sites if and only
  if every requested constant equals the old raw word at that site.
  Removing an implicit relocation exposes its old addend. Removing an
  explicit relocation exposes a potentially unrelated destination word.
  The [revision planner](../verification/RelrRevisionPlan.lean) checks
  compatibility before issuing an edit.
* In the same file, `Delta.achieved`, `Delta.incoming_exact`,
  `Delta.required` and `Delta.minimal` prove two lower bounds. Every
  successful relocation-only patch from the same state providing the
  requested pointers with the same representation needs at least as many
  incoming records and at least as many packed addend stores as the
  generated delta. The competing patch can choose its own retirement
  predicate, mapping, reservations, order and extra records. The count
  includes explicit rows supplied separately. The addend bound counts
  writes before the table payload and dynamic tags are appended. The
  proof gives no lower bound on total bytes written, file operations,
  compaction cost or running time.

## Hypotheses and checks

The field sites must be distinct members of the fixed application slot
set. Each address and addend must fit in 64 bits. The number of slots plus
the number of requested fields must be less than 2⁶¹. The delta proof also
uses the valid mixed state invariant, including uniqueness across tables.
For physical execution, both planners require the same admissible placement
conditions described in [the mixed history proof](relr-dual.md).

The planners are executable Lean specifications. The results do not
establish that Rust computes the same minimal delta from arbitrary input
objects. They feed [the mixed transaction and loader proofs](relr-pipeline.md)
with concrete generated requests. No production linker code runs these
planners.

Run `scripts/check-relr-proof.sh` to include the
[executable fixture](../verification/RelrSourceEditExamples.lean). It
enumerates all 6,561 ordered pairs of four-slot states. Each slot can
be fixed or relocated with addend zero or minus one. It checks incoming
sites against an independent comparison, checks the source observation,
repeats each request and probes both tables with one byte too little
where possible. There are 11,664 capacity refusal probes.
