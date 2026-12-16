# GNU archive preparation and thin members

The GNU symbol map gives names and member header offsets. It does not
give the binding needed to distinguish strong, weak and COMMON symbols.
The checker follows two paths. It reads actual ELF symbols for
[extraction](dyn-archive.md), and independently checks map coverage
and the sequence of names assigned to each physical header.

## Machine-checked statements

[DynThinIndex](../verification/DynThinIndex.lean) reads big-endian 32-
and 64-bit counts and offsets from `/` and `/SYM64/`. `decoded` and
`slot` prove that all offsets fit the declared table, every row uses
the corresponding word and each name consumes its bytes through the
first NUL. Trailing bytes are allowed. `shard` and `grouped` prove that
ordered concatenation and grouping by offset preserve the sequence of
names even when a header appears in multiple runs.

[DynThin](../verification/DynThin.lean) walks the 60-byte headers. Only
the map and long-name table have inline bodies in a thin archive.
`coverage`, `bounds` and `positions` prove contiguous coverage up to a
possibly absent final pad byte, bounded body ranges, strict physical
ordering and separation. The reader resolves short names, long names
with directory separators and GNU nested `/offset:origin` members.
`opened` connects fetched data to the archive directory and an external
file snapshot. For a nested member it also requires a regular archive
with a valid header at the stated origin and proves the returned
slice is in bounds.

[DynThinExtract](../verification/DynThinExtract.lean) checks the map
against the defining occurrences in all member bodies. `prepared`,
`offsets` and `unique` preserve the order and identity of every member.
`providers` characterizes lookup by header offset. The permutation
check preserves duplicate definitions, including repeated weak names.
For a verified output, `verified` combines preparation with the unique
extraction trace and the correspondence between input selection and
physical markers in the output.

## Comparison with Rust

Compile DynThinIndex, DynThin and DynThinExtract after DynArchiveInput
and run the following from the checkout with those modules on LEAN_PATH.

```sh
python3 verification/dyn_thin.py --linker target/debug/bald-elf
```

[The Rust probe](../verification/dyn_thin_probe.rs) calls
`parse_archive_at_path_with_stats` with a different diagnostic label and
native path. [The replay](../verification/DynThinReplay.lean) compares
every member's contents, name, size, offset and index names against
the production parser, then checks complete linked files for marker
selection. [The driver](../verification/dyn_thin.py) uses GNU and LLVM
ar, duplicate basenames, an odd-sized member, an omitted pad byte,
nested origins, reordered maps, both word widths and LLD without an
index. The comparison covers 14 archives, 82 members, 175 index slots
and 102 Bald links. It rejects 412 changes to headers, paths, map
entries, external snapshots and extraction choices.

## Assumptions

The native snapshots, directory after any remapping, file opening and
host path resolution are inputs. The thin size field is a hint. The
external data may have a different size. The certificate requires
available files and a valid map if present. Bald can defer a missing
member in GNU mode and some extraction paths can ignore a stale map.
These checks do not prove all malformed-file or deferred error behavior,
BSD-specific headers, bitcode summaries, arbitrary filesystem changes,
the compiler or the entire Rust implementation. The ELF and marker
contracts are those in DynArchiveInput. The replay tests first-level
selection from an archive under forced roots and whole-archive mode.
