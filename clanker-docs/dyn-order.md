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
The relative run contains the files' relative sites followed by the GOT
relative sites. The symbolic run starts with imports, TLS and authenticated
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

[The extractor](../verification/dyn_order.py) checks 77 normal MIR graphs
across five crates. It projects the split of the ELF information word,
IFUNC predicate, AArch64 authenticated type, category and secondary keys,
and increments in the counting and scattering passes. The resulting
[Lean definitions](../verification/DynOrderMir.lean) depend on conditional
edges and operands. The enum declaration gives the category numbers. The
caller selects the full key only when both LLD mode and combining are
enabled. The checker requires equal increments for even, odd and trailing
records and addition of both counters. Eighteen edits must change the
projection or violate those checks.
The digests guard reviewed code outside these expressions, including
the caller's region selection and the range-sort control flow.

`staged_key` proves that reading the two little-endian staging words
recovers the same key as inspecting a typed, representable source
record. This includes the targets whose final files are big-endian.
The category priority is as follows.

| Category | Selection |
| --- | --- |
| 3 | IRELATIVE or AArch64 authenticated IRELATIVE |
| 2 | Otherwise, a defined IFUNC in GNU mode |
| 0 | Otherwise, an ordinary RELATIVE |
| 1 | All remaining records |

Ascending order puts resolvers last. LLD combined relocation sorting
uses symbol index and then offset as secondary keys. All other sorts
preserve the order within each category. The model handles a joined
GNU region, the main pool and individual groups. An unselected region
keeps its original order.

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
python3 verification/dyn_order.py
python3 verification/dyn_order_native.py --linker target/debug/bald-elf
```
