# GNU export lookup after ordering and serialization

A name exported from a shared library must lead to the same definition
through `.gnu.hash` as in the original order of the symbols: the first
strong one with a default version, otherwise the first weak one. Nine Kani
proofs with four or eight exports checked this until December 2026. The
theorems below hold for any number of symbols.

1. [ExportOrder](../verification/aeneas/ExportOrder.lean) proves the sort
   by bucket. Each run of symbols writes its positions to slots of its own,
   and sorting the groups by their low bits gives the stable order. Symbols
   of one name therefore keep their order.
2. [DynHashRefines](../verification/aeneas/DynHashRefines.lean) proves the
   hash of any name, whatever follows its NUL. `Index.producer` proves that
   the table built from ordered exports holds each of them. It models the
   writer's loop ([details](dyn-index.md)).
3. [SymbolRecords](../verification/aeneas/SymbolRecords.lean) proves that a
   symbol is narrowed to ELF32 exactly if its size and value fit, or its
   value is a negative thread-local offset, and that reading the 16 bytes
   gives it back. An ELF64 record is copied as it is.
4. [HashedNames](../verification/aeneas/HashedNames.lean) proves the
   lookup. If the chains hold every visible definition, its answer is that
   of a scan of all symbols, including names with an explicit version.

The theorems do not cover the gather of the other tables in the new order,
the parallel schedule, section placement or the byte layout of the Rust
structures. The [native tests](../crates/bald-layout-dyn-gnu-order/src/lookup.rs)
do. They order, write and read back two fixtures in both widths and hash
modes, and compare 3,584 lookups with a scan of the original definitions.
They also compare the bytes of symbols and strings with the ABI offsets.

```sh
scripts/check-crates-aeneas.py --format elf /path/to/aeneas layout-dyn-gnu-order input-elf32 dso-gnu-hash
cargo test -p bald-layout-dyn-gnu-order
```
