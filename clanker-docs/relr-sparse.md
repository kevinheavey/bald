# Sparse RELA compaction from Rust MIR

The [in-place writer](../crates/bald-elf-replace-tables/src/in_place.rs)
can update a few records in a large table without rebuilding that table.
[The translated writer](../verification/RelrSparseMir.lean) follows the
same three passes. It pairs arrivals with holes, appends any remaining
arrivals and fills the holes that still matter by reading backwards from
the old tail. A final contiguous write replaces the nonrelative suffix.

The [Aeneas path](relr-rust-decode.md#mixed-edits) extracts all three
loops from the production macro and [proves their ordered writes](../verification/aeneas/RelrSparseFill.lean)
against the shared [compaction plan](../verification/RelrSparsePlan.lean).
It also checks admission, size, offsets and encoding without the Python
translator. The MIR check below independently checks the Rust loops
and their wiring into the surrounding writer.

## Which records move

Let the original relative prefix contain six rows numbered 0 through 5.
Delete rows 1, 2 and 5 and add one relative. The new prefix has four
rows. The incoming row goes to position 1. The remaining holes are 2
and 5, but only 2 needs filling. Scanning backwards skips the deleted
row 5 and donates row 4. The old image remains available for this read,
even if the new nonrelative suffix will overwrite it.

[RelrSparseIndices](../verification/RelrSparseIndices.lean) proves that
the ascending index filter produces exactly the deleted positions in
strictly increasing order. In particular this discharges the ordering
precondition of binary search. The reverse range, excluding positions
found by that search, yields exactly the surviving tail rows in reverse
order. Every row read succeeds.

[RelrSparse](../verification/RelrSparse.lean) links these facts to the
[independent compaction model](relr-dual.md).

* `fill_exact` gives equality of the ordered list of destination and
  row pairs for arbitrary finite inputs. The donor iterator never runs
  out. The append and donation passes cannot both emit a write.
* `stage_exact` predicts every queued byte write, including the absence
  of an empty suffix write. If the final size exceeds capacity, the
  capacity check can fail with writes already staged. `rollback` proves
  that truncating to the caller's checkpoint recovers the original
  queue on that branch.
* `publication` starts from a relative prefix and a nonrelative suffix.
  It proves the actual bytes after every permitted schedule and preserves
  every byte outside the new live extent. Inputs need no unique row IDs.
* `plan_exact` specializes the sparse transaction to the relative-only
  checkpoint. [The strategy runner](../verification/RelrDualRust.lean)
  uses the translated full writer, and on selected reuse replaces its
  RELA portion with the translated sparse queue. It keeps the exact
  RELR writes from the first transaction.

## Comparing both writers

[Sparse.equivalent](../verification/RelrSparseOrder.lean)
compares sparse publication against the compiler-derived stable ordering
and encoder on full ELF64 records. For any machine relative kind, the
live byte extent and the split point agree. Decoding the scheduled
sparse result gives a permutation of the stable writer's relative
prefix followed by the exact same nonrelative rows. Even the suffix
**bytes** agree. This includes symbol indices and signed addends.
The theorem assumes a stable sort, correctly partitioned old records,
representable fields, matching original prefix bytes and sufficient
mapped output space. The comparison starts after admission. It does not interpret
symbolic loader operations or prove symbol resolution.

## Implementation boundary

[The reader](../verification/relr_sparse_mir.py) recognizes the normal
control-flow graph of `in_place` and its ten closures in rustc
1.100.0 dev MIR. It checks call arguments, closure bindings, checked
arithmetic, switch edges, both donation failure branches and the loop
back edges. Source positions are replaced by closure identities.
Comparisons, operand choices, slice starts, range bounds, the suffix
limit and returned count feed the translation. An unrecognized normal
block or a difference from the checked-in Lean program fails the check.
For thirteen synthetic MIR variants, Lean runs the translated programs
and requires changed observations on concrete inputs. The witnesses
compare guard decisions at the two boundaries, ordered writes, sizes
and counts in scenarios forcing donation, growth and suffix retention.
Another 21 unsupported graph changes are rejected.

The input to the index computation is a valid immutable table of
complete 24-byte records, split at the supplied relative count.
Dynamic lookup, machine kinds, span validation and integer conversion
are preconditions. `admitted` checks the address and size pair, the
split and the 4,096-row suffix limit. The mixed history uses a stronger
reuse guard. The pure list model assumes successful allocation, ordered
parallel collection, the contracts of the standard iterators and
binary search, row codec and write queue operations, and the semantics
of the area capacity check. It excludes panic cleanup. The compiler
and translator remain trusted.

For the 64-bit implementation, `arithmetic` supplies a sufficient
envelope for the arithmetic in staging. If the byte size of the old
table plus all arrivals is below 2⁶³, and adding that maximum extent
to the file offset stays below 2⁶⁴, then the indices, products and
offsets fit, even on late rejection. Rust allocation and slice validity
remain separate requirements.

Run `scripts/check-relr-proof.sh` with Lean 4.12.0 and the workspace
toolchain. With the compiled Lean modules on `LEAN_PATH`, run the
sparse translation and mutation witnesses separately with

```sh
out=$(mktemp -d)
cargo rustc --locked --lib -p bald-elf-replace-tables -- --emit="mir=$out/tables.mir"
python3 verification/relr_sparse_mir.py --mir "$out/tables.mir" --check
```
