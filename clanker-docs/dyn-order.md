# Runtime relocation order

A resolver can read data populated by earlier relocations. Bald reserves
a prefix of ordinary dynamic relocation records for base-relative sites.
It can subsequently reorder a table before converting it from staging
byte order to the target's byte order. This work covers the ordinary
ELF REL and RELA tables for all 21 Bald target variants.

## File runs and the relative reservation

[DynOrderInput](../verification/DynOrderInput.lean) defines the interface
to [backend decisions](../verification/DynBackend.lean). A file supplies
its selected rows in discovery order, with a lane for relative, symbolic,
thread-pointer or indirect-relative records. `file_order` proves that
joining each lane across the files has exactly the same order as filtering
the joint input once.

[DynOrder](../verification/DynOrder.lean) models the two cursors in
[write_dynamic_impl](../crates/bald-output-dyn-relocs/src/lib.rs).
The relative run normally puts the files' relative sites before the GOT.
In GNU x86-64 and x32 modes, a scripted GOT goes first with `-z nocombreloc`
and no input relocation layout. Input-only claims skip the GOT.
[OrderSort](../verification/aeneas/control/OrderSort.lean) checks the
selection conditions and both write orders against the extracted control
graph. It uses the same `relativeRuns` as the pool model. The pool takes
the computed GOT-first flag as an input. The symbolic run starts with
imports, TLS and authenticated
GOT records. File symbolic and thread-pointer sites follow, then
authenticated data, indirect relatives, IFUNC and authenticated resolver
records. Input-only script claims omit the appropriate global streams.
These lists specify the final physical order of successful writes.
Some symbolic writes execute before their preceding relative prefix.

* `files_complete` and `exact_pool` prove preservation of every selected
  record and its multiplicity, including duplicates and empty runs.
* `reservation` characterizes acceptance by the checked relative-prefix
  end test. It implies the exact relative count and a representable
  end. The test distinguishes multiplication overflow, addition
  overflow and a mismatch with the actual cursor.
* `count_prefix` proves that taking the reserved count from the final
  ordered stream gives all and only the category-zero records. Dropping
  that count gives exactly the rest. The assumptions are an accepted
  reservation and correct classification of the two input lanes.

## Sorting and publication

The [Aeneas key proof](../verification/aeneas/DynRelocKey.lean) starts
from the closure inside Rust's `records`. The fork's `-focus-function`
option selects it together with the nested word reader and symbol
predicate. Aeneas translates the function and duplicates the continuation
at a borrow join. Lean proves that, for any complete record of a supported
layout and any symbol slice, both loads succeed and the returned category
number, symbol and offset agree with [the shared key](../verification/DynOrderMir.lean).
`stage_fields` connects the same two byte ranges to `fromStage`.
[The cursor proof](../verification/aeneas/DynPrefix.lean) verifies
`expected_end` including both overflow diagnostics.

[OrderKey](../verification/aeneas/control/OrderKey.lean) checks the four
layout selections, staging endianness, authenticated type, shifts, masks
and category tags in Charon's unstructured graph.
[OrderSort](../verification/aeneas/control/OrderSort.lean) checks the
secondary key, both counters, the trailing increment, scatter cursor
and which sort runs. It also checks all four calls in the writer,
including the span across split hosts. The checker swaps conditional
successors and changes typed operands as negative controls.
The [manifest](../verification/aeneas/control/order.txt) also pins the
surrounding bodies and closures. A digest detects drift in reviewed code.

`staged_key` proves that reading the two little-endian staging words
recovers the same key as inspecting a typed, representable source
record. This includes the targets whose final files are big-endian.
The category priority is as follows.

| Category | Selection |
| --- | --- |
| 3 | IRELATIVE or AArch64 authenticated IRELATIVE |
| 2 | Otherwise, a symbol that this output defines as an IFUNC |
| 0 | Otherwise, an ordinary RELATIVE |
| 1 | All remaining records |

Ascending order puts resolvers last. `resolver_run` proves it: in every
mode that sorts, the records that make the loader run one of the image's
own resolvers end the table, after every record that fills a word such a
resolver may read. LLD combined relocation sorting
uses symbol index and then offset as secondary keys. All other sorts
preserve the order within each category. The model handles a joined
GNU region, the main pool and the group policy shared by the split-host
span and individual groups. An unselected region
keeps its original order.

Category 2 applies in LLD mode too, although LLD has no such category. It
sorts `R_X86_64_64 chosen` among the other symbolic records by symbol
index. glibc runs a library's own resolver when it applies such a record
(an absolute word or a `GLOB_DAT` slot), so the resolver could read
a pointer that no record had filled yet and choose the wrong function.
LLD 18 and 23 link such a program wrongly, GNU ld correctly. Until
2026-12-23 Bald followed LLD here. Nothing else in the table moves:

* `DT_RELACOUNT` counts category 0 only. LLD mode under `-z nocombreloc`
  still sorts by category and writes a count of 0.
* RELR words name no symbol, and the loader applies them before the table.
* Android packing starts from the sorted table and keeps its order.
* `JUMP_SLOT` records have a table of their own, which the loader applies last.

An incremental patch keeps the same order. It used to append each new
symbolic record at the end of the table, after the resolvers' records, in
both modes. [Stage](../crates/bald-elf-replace-stage/src/lib.rs) has the order, and the
[replacement writer](../crates/bald-elf-replace-tables/src/lib.rs) now places new records before those whichever way it writes the table: in
place, from the surviving rows, or whole. These proofs do not cover that
last step of a patch. `records_that_run_a_resolver_stay_last_on_every_path`
tests it on the three machines that patches support.

[DynOrderScatter](../verification/DynOrderScatter.lean) proves the
position of a record for **any** division into worker chunks. It adds
the total count in earlier categories, the matching count in previous
chunks, and the matching count earlier in the current chunk. The
record occupies precisely that index in the stable partition.
`bounds`, `disjoint` and `distinct` prove the bounds and separation
of positions. The run permutation proves preservation of total length.

[DynOrderSort](../verification/DynOrderSort.lean) proves sortedness,
permutation and equality of the full sublist for each tied key.
Stability includes differing addends and repeated identical records.
`canonical` proves uniqueness. `early_exit` and `no_secondary`
justify the ascending-order shortcut and the pure partition path.
`offset_only` proves that partitioning a single-symbol run by sampled
offset ranges and independently stable-sorting the ranges gives the
same list as a direct stable sort. The theorem allows repeated split
points, empty intervals and arbitrary input sizes.

`staged_order` lifts key recovery to the entire permutation.
`staged_file` uses [the wire proof](dyn-wire.md) to connect final
target-endian bytes to the loader's accepted request list. It proves
the exact number of requests and the ordinal, symbol, site, type and
explicit addend for every reordered record.

## Comparison with Bald

The [Rust probe](../verification/dyn_order_probe.rs) calls the production
sorter, end guard and byte-order pass. The [Lean replay](../verification/DynOrderReplay.lean)
checks 4,620 records and 105 reservation outcomes across 21 targets and
four combinations of policy flags. The Rust probe also compares eight
large and boundary cases against a direct stable sort. Sizes include
16,383, 16,384, 16,385 and 262,145 records, with both a single-symbol
input and mixed keys. Each regular sort is run twice to test idempotence.

The [native harness](../verification/dyn_order_native.py) links six
objects per ordinary image. It derives the expected rows from their
known reference pattern and the output dynamic symbols. It compares
all 61 relocation tables and rejects 244 file edits that exchange
whole records. PPC64 ELFv1 must produce the two expected LLD-mode
diagnostics. Two further x86-64 links exercise interleaved IFUNC,
IRELATIVE, ordinary and relative inputs. The expected order must differ
from the result of bypassing the sort.

## Boundaries

The specification assumes the caller supplies the intended region,
its symbols and flags, valid record boundaries, and selected global
and per-file streams. It models indexed iteration, splitting at sorted
boundaries, stable library sorts and disjoint writes by their contracts.
The scatter and sorting proofs establish the required index and ordering
equations. Rust memory semantics, scheduling, allocator behavior,
the translation and arbitrary compiler IR remain trusted. The reservation
test models the checked guard, without claiming recovery from earlier
unchecked cursor arithmetic. A failed link need not publish a file.
The publication theorem requires agreement with the physical mapped
table, including its address and size. Compressed formats, separate PLT
streams and deciding which regions a script claims require other stages.

After compiling DynWire, compile DynOrderInput, DynOrderMir,
DynOrderScatter, DynOrderSort and DynOrder in that order. With those
modules on LEAN_PATH, run these commands from the repository root.

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_order_native.py --linker target/debug/bald-elf
```
