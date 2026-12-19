# Mixed relative relocations in the replacement linker

> **Deleted (2026-12-19):** the Kani checks in `bald-elf-replace-tables`
> (X112 and X199–X208) were removed to keep the crate under the
> 1,000-line limit. The sections below are historical; the native
> replay tests in `src/replay.rs` remain.

On ELF64 a new relocation goes into RELR if its type is the machine's
relative relocation, its symbol is zero and its address is even. The
file then holds the implicit addend at the place being relocated. An
odd relative instead keeps its explicit addend in RELA. When updating
an existing RELA table, the linker can fill holes and shorten or extend
the relative run in place. The next edit reads the result from disk.

[The general Lean proofs](relr-dual.md) cover the list and file models.
The Rust checks below use production operations from that path. The
[mutation catalog](../scripts/kani-compositions.tsv) identifies the
specific operation changed for each Kani harness and the expected
failed assertion.

## Rows and loader effects

The mixed-table checks
use these bounds.

* Two arbitrary ELF64 RELA records start at an unaligned offset. The
  wire fields, indexed read and slice visitor must agree. A ragged
  input rejects the entire slice before any record is observed.
* For two arbitrary input rows and two optional target bindings, a
  lookup uses the complete 32-bit symbol index. The first missing
  binding stops the visit. This covers the local lookup given the
  bindings, leaving symbol resolution to the caller.
* For an arbitrary index in an already partitioned input of any
  representable slice length, the production singleton classification
  reconstructs the count and byte cutoff given the counts to its left
  and right. The native test checks the actual multi-row sort. Kani
  did not verify the direct three-record sort and readback.
  The [general ordering proof](relr-order.md) handles arbitrary row
  counts under the stable-sort contract.
* For x86-64, AArch64 and RV64, the actual machine lookup and routing
  of an arbitrary record must agree with the respective ABI numbers
  8, 1027 and 3. Residual rows retain all four fields. Prefix membership
  uses the kind alone, so a nonzero symbol prevents packing even if
  the kind is relative.
* For a single RELR literal and one odd x86-64 relative RELA record
  with disjoint word ranges, an arbitrary byte has the expected value
  and visit count under every bias. The Rust route, packed addend,
  cursor and RELA bytes feed the check. The two loader operations are
  modeled explicitly. The old value at the RELA destination is arbitrary.

## Sparse update

The compaction checks
share [the extent and movement operations](../crates/bald-elf-replace-tables/src/lib.rs#L225)
with the replacement linker.

* Three records at an unaligned file offset test the address, used
  length, available bytes and optional prefix count. An independent
  check varies total length up to 4,098 records and the count over all
  64-bit values. The 4,096 limit applies to the nonrelative suffix.
* Appending two records to one retained relative checks the exact
  staged destinations, the encoded and recovered payloads and the
  checked byte reservation. A refusal can leave writes staged.
* For every deletion mask on three relative rows with one arrival,
  observe the input ordinal moved to each destination. The resulting
  prefix contains each kept row and the incoming row exactly once.
  No slot may be written twice.
* For five relative rows with two initial holes and one more hole
  anywhere among the final three, donors are taken backwards from the
  surviving suffix. A removed final record cannot be used as a donor.

The hole list is supplied in increasing order, as produced by the
indexed parallel filter. The ordinal checks depend on copying whole
records. They do not model allocation, thread scheduling or the
implementation of the standard library sort. On x86-64 with Rust
1.100.0, release mode, one codegen unit and LTO disabled, the 35,517
instruction bytes in the optimized replacement tables object matched
those from the original implementation at `d8c8f49d3d`.

## Native replay

[The replay](../crates/bald-elf-replace-tables/src/replay.rs) starts
with parseable ELF64 little-endian bytes, both tables present and empty.
Each of three fields can be absent, packed, an odd relative or a
symbolic RELA. The generator builds a closed walk through all 64 × 64
ordered pairs of states, then checks the walk for complete coverage.
Every output becomes the next input. Even a self-transition refreshes
the addends. Across three machine types this gives 12,288 successful
edits and 4,224 additional probes with the residual table one byte short.

The test runs the actual RELR rewrite, sparse RELA writer, full-table
ordering, byte queue and image parser. It supplies the changed ranges,
the input records and the two fixed tag destinations for the residual
size and count. A failed growth probe discards its own write queue.
After each success the reopened tables must recover the original
records, the expected count and the stable order of nonrelative
records. Bytes between the table reservations must survive. The
fixtures never execute machine instructions or resolve dynamic symbols.

```sh
cargo test --locked -p bald-elf-replace-tables --lib
python3 scripts/kani.py bald-elf-replace-tables
```
