# Producing the GNU dynamic symbol index

[The export-order proof](dyn-export.md) constructs the ordered suffix
required below from classified globals and copy aliases.

The Lean theorem `Relr.Dynamic.Index.producer` connects the GNU hash
writer to `HashIndex.Table.candidates`, the ELF64 lookup procedure in
[the hash verification](dyn-hash.md). The inputs are a nonempty
unindexed prefix of dynamic symbols, including symbol zero, and exported
byte strings ordered by GNU bucket. For every such input it proves
successful construction and an equivalence for every query and index.
Lookup returns the index exactly when it lies in the exported suffix and
its spelling equals the query. This includes empty suffixes, duplicate
names, hash collisions and absent queries. The proof derives termination
of each needed chain walk. It requires no successful output revalidation.

## Production code and proof

Aeneas translates the production `bald-elf-hash` code. The
[loop](../verification/aeneas/DynHashLoops.lean),
[chunk](../verification/aeneas/DynHashGroups.lean) and
[entry point](../verification/aeneas/DynHashRefines.lean) proofs establish
`gnu_hash` and `gnu_hash_cstr` for arbitrary byte slices on the pinned
little-endian target. They cover both iterators, the first 16 bytes,
early exits and the packed NUL test, so the block loop has no Kani harness.
They also prove the table dimensions
for a positive word width and the table size for words of at most eight
bytes. The proof discharges the overflow bound for `next_power_of_two`. All four theorems hold with and without overflow checks.

[GnuTable](../verification/aeneas/GnuTable.lean) proves the shipped loop with its stores (`write_gnu_table`), for 64-bit files: if it
succeeds, the section holds a right table for the hashes that it asked for, whatever was there before. [HashNames](../verification/aeneas/HashNames.lean) proves
that each hash is that of the symbol's own name, or the one that layout stored for it. For 32-bit files [a Rust test](../crates/bald-output-dyn-meta/tests/hashes.rs) compares whole tables with an independent construction.

`verification/DynIndex.lean` proves the following steps.

* `zero` establishes the exact word-at-a-time NUL test for all four-byte
  inputs using kernel-checked arithmetic. `checked_products` bounds the
  checked integer products. `four_bytes` reduces the optimized polynomial
  to four wrapping byte updates.
* `direct_hash` proves the chunked algorithm on arbitrary bytes.
  `string_hash` covers short names, the first 16 bytes, bounded blocks,
  tails and arbitrary data after the first NUL. Both produce
  `HashIndex.gnuHash` on the same name.
* `dimensions` proves a positive bucket count and a power-of-two word
  count. `ordered` characterizes successful iteration in both directions.
  `bloom`, `first_head`, `empty_head` and `chain` prove both required
  bits, the first symbol of each run, zero empty buckets, all 31-bit
  fingerprints and the precise chain end bits, including the final row.
* `candidates` follows the generated bucket head and proves that the
  existing lookup procedure reaches each matching symbol within its
  fuel bound. `producer` composes this with hashing, dimensions and
  successful construction. `wire_size` proves the serialized length.

## Evidence and boundaries

The proofs trust rustc, Charon, Aeneas and the standard library models. The model starts with an ordered suffix.
[ExportTable](../verification/aeneas/ExportTable.lean) proves the sort and the assignment of aliases to dynamic symbol indices. Which symbols are
exported is a separate obligation. The model of the writer uses word-valued functions for
its mutable arrays. `GnuTable` proves the shipped one directly. [DynGnuTable](../verification/DynGnuTable.lean) connects its bytes to
`HashIndex.readGnu` and `Table.valid`, without this model. The candidate theorem concerns the formed
table. Byte correspondence to production writes is tested on real files.
The table writer permits 32-bit words in the model. The composed
candidate proof uses the ELF64 reader.

With the workspace toolchain, Lean modules and Bald linker built, run

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_index_native.py --linker target/debug/bald-elf
```

The replay reads the actual dynamic symbols and GNU table address in 18
linked shared objects, covering GNU-only and dual-hash output, two imports,
empty exports, bucket and bloom size changes, long names and 32 colliding
exports. It recomputes the complete serialized table, checks its loaded
bytes and candidate lists, and rejects 140 changed header, bloom,
bucket and chain observations plus a descending bucket sequence.
