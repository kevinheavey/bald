# Ownership of pinned and folded sections

The checker distinguishes the current body, a previous public entry and
the capacity recorded for a symbol. They can have three different ranges.
This matters when the winning definition changes from one object to another.

## Physical ownership

[Placement.Safe](../verification/LinkPlacement.lean) requires positive
extents and checks both file offsets and virtual addresses. In the ordinary
static certificate, `Certified.unique` gives at most one effective owner
of any byte in either coordinate system. `Safe.preserved` proves that
a queue of arbitrary subrange writes in other physical owners preserves
every byte in a retained range. The proof requires ownership of each write.

[The pin replay](../verification/LinkPinsReplay.lean) matches a private
copy of the object seen at the pin branch with a unique input in the
command. It reads the section size and alignment from that input. For
each global label it looks up the preceding winner, then uses the previous
cache, replacement record and ELF mapping to recover the old extent. If
the name has a retained public entry it checks the executable mapping of
the entire reservation, the jump and its destination. It includes this
reservation in the disjointness check alongside the body.

In one transition the previous function body was at `0x255004`. The
four-byte replacement reclaimed a 68-byte jump reservation at `0x201074`.
Another transition kept a 52-byte body in a slot with a recorded capacity
of 68 bytes. The claims must agree with the recorded capacity. The
exclusivity proof uses the owned extent, so a larger remembered capacity
cannot justify using a neighbor's bytes.

`Pins.accepted` proves alignment, agreement of every observed definition on
the chosen address and sufficient room, publication at the predicted file
and virtual coordinates, and separation from all other owners on both sides
of the edit. The private observer recorded 60 pin decisions with 83 symbol
ranges in the default run including table growth. The 558-command triples
walk alone supplied 348 decisions and 478 ranges. Controls mutate the base,
size, alignment and a definition in each row.

## Sharing and splitting code

[The ICF checker](../verification/LinkFold.lean) allows equal file and
virtual extents for read-only executable sections. It retains every logical
reference but coalesces physical fields only if kind, offsets, target and
addend agree. Every field is checked against the output. `Accepted.references`
relates the decoded call and absolute pointer to the same winning definition.
`equivalent` compares observations in logical site order, even if the
incremental and fresh builds coalesce different pairs.

A missing whole-function name can be recovered through an ordinary
ABS64 reference from a separately named address table. A different named
representative must have that address and size. The tested linker retained
the labels, so a positive control removes a name to exercise recovery.
Negative controls include stale pointers and calls with the name removed,
a corrupt tail jump, changed shared bytes, an inconsistent symbol,
partial overlaps, writable aliases and missing or duplicate protected ranges.

`held` checks the generation. `inventory_exact` relates the nonempty held
intervals from the original full link to its shared contributions.
`retained_or_disjoint` proves that current code occupying such a range
has the original contents, or clears the entire range in both coordinate
systems. The checker verifies the preservation premise from the actual
files. An abandoned proposal can disagree with the final location only
for an observed split with changed bytes.

[The lookup proof](../verification/LinkFoldIndexReplay.lean) models the
partition by start offset and the reverse search in `Folds::holds`. It
checks monotone starts and saturated ends, with zero-length markers
treated as one byte. Each marker must lie inside shared storage.
`protected_exact` relates the lookup to overlap with a shared contribution
for every query under those conditions. A [Rust probe](../verification/link_fold_probe.rs)
reopens the actual record, checks rejection of a stale generation and
queries the production function at boundaries, adjacent bytes and
saturating lengths.

[Two histories](../verification/link_folds.py) edit opposite sides of
a folded pair. Another pair shares a relocated tail jump throughout.
The histories include two full links and six re-placements, each compared
with a fresh link and executed. Lean checked 576 logical fields, 16 pins,
10 shared attempts including two splits, and 1,064 production lookups.
The observer and ordinary builds produced identical executables.

## Reproduction and assumptions

The default cases run in `scripts/check-relr-proof.sh --images`. For the
longer observer walk use a triples manifest from the [history run](link-history.md)
and compiled modules on `LEAN_PATH`.

```sh
python3 scripts/test-subreaper.py python3 verification/link_observed.py \
    --linker target/debug/bald-elf --baseline "$work/links" --triples
```

The fixtures use static x86-64 objects with identifiable sections and
ordinary global labels. The fold histories use a direct input list and
`--icf=all`. The folded-image audit starts from the object snapshots and
checks both outputs. It does not extend the ordinary command grammar,
verify the hash-based name table or predict every choice of representative.
The pin proof requires unambiguous object bytes, consistent pins and a
prior owner or verified jump reservation. It does not derive arbitrary
free lists or prove that all Rust paths satisfy the checks. As in the
[observer build](link-observer-build.md), faithful capture and the ELF
readers remain assumptions. No production instrumentation is required.
