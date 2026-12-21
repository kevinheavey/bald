# Dynamic hash lookup and version ties

A library can export both `f@V1` and `f@@V2`. Both dynamic symbols have
the same name bytes `f`. The SysV chain can traverse them in the reverse
of the order used by GNU hash. Stopping at the first matching name would
lose a candidate needed for version selection.

[DynHash.lean](../verification/DynHash.lean) reads the ELF64 dynamic tags
DT_HASH and DT_GNU_HASH through file-backed load segments. Either or both
formats can be present. When both occur, the certificate requires both
to pass and uses GNU for search. It checks the entire walked range,
including rows that the caller excludes from the export set.

## Counting symbols independently

When section headers are present the reader requires exactly one
allocated SHT_DYNSYM with
24-byte entries. Its virtual address must match DT_SYMTAB. Its file
offset must match the translation of the entire extent. Its sh_link
must point to an SHT_STRTAB matching DT_STRTAB, DT_STRSZ and the
string table's file translation. Section names play no role.
`HashIndex.count_exact` gives the section header witness, exact byte
size, stride, uniqueness and mapping for this case.

This matters when a GNU chain ends early. Inferring the symbol count
from that same terminator would prevent the checker from seeing the
omitted rows. The section count also includes undefined symbols after
symoffset in a file whose GNU buckets are all empty. Such a file can
pass only if the caller has no searchable definitions. The low-level
`HashIndex.decodeCounted` takes an externally established count for
a caller that already has one. When e_shoff is nonzero and e_shnum is zero, the reader obtains the extended
count from sh_size of the null section. It checks the full extent before
enumerating any header.

With no section table, e_shoff, e_shnum and e_shstrndx must be zero.
The reader uses DT_HASH nchain when present. `HashIndex.count_exact`
then gives a `SysvExtent` witness for the absent directory, physical
nchain location and full symbol mapping. A malformed section table
cannot silently fall back to another source.

For a sectionless GNU-only file, the
[extent checker](../verification/DynHashBound.lean) accepts a packed
array of ELF64 symbols ending exactly at the nearest following
DT_STRTAB, DT_VERSYM or DT_GNU_HASH. It requires an aligned start,
24-byte stride, a null first row, no further null rows and a contiguous
file mapping through the next table's first byte. It checks separation
from the other lookup tables, including the GNU prefix and chains when
they precede the symbols. The chain terminators never set the count.
`HashIndex.boundary` and `uniqueCount` prove the nearest boundary and
unique physical count for this `GnuExtent` case. A layout with no
following lookup table or a partial row fails. The packed layout is an
admission condition. ELF does not encode enough information here to
distinguish arbitrary padding that itself encodes valid symbol rows.

## What the proofs establish

* `HashIndex.walks` proves that all bucket walks together are a permutation
  of the hashed index range. A SysV walk follows chain indices to zero.
  GNU walks successive indices until the low bit of a chain word is set.
  An invalid index or failure to terminate within the table fails admission.
* `HashIndex.reaches` recovers a terminating walk for every hashed index
  from the bucket computed for its name. For GNU hash the entry must also
  pass both 64-bit bloom probes and the 31-bit fingerprint test.
* `HashIndex.candidates_nodup` proves that a query cannot return a given
  index twice. Different indices with the same name are allowed.
* `Relr.Dynamic.hashes_exact` proves that the decoded count agrees with
  the supplied dynamic names, and in every accepted table, for **every**
  query and index, lookup returns that index exactly when the caller
  marked it searchable and its name bytes match. This includes queries
  that have no matching definition and names with arbitrary collisions.
* `HashIndex.preferred` identifies the selected table with the GNU
  reader at DT_GNU_HASH when present, or the SysV reader at DT_HASH.
  `Relr.Dynamic.order_exact` proves that filtering the flattened bucket
  order for a name and export set gives exactly the candidate sequence
  obtained by looking up that name in this table. All matches come from
  its own bucket, in chain order. The proof preserves ties between
  different versions of the same name.

## Evidence and limits

The 40 executable checks in the module cover both formats individually
and together. Two tables have swapped bucket heads with intact row
coverage. Other checks exercise cycles, bad indices, missing bloom bits,
chain markers, mismatched fingerprints, colliding version names,
incorrect symbol counts and empty hash tables with trailing imports.
Run `lean -DwarningAsError=true verification/DynHash.lean` with the
[dynamic proof prerequisites](relr-dynamic.md) on LEAN_PATH.

Run the [native hash replay](../verification/dyn_hash_native.py) with
`python3 verification/dyn_hash_native.py --linker target/debug/bald-elf`
after compiling DynDirectory and DynHash. This checks Bald and GNU ld
on 32 distinct exports with identical GNU hashes. The extended fixture
moves SHT_DYNSYM to index 65536 and uses the null header to record a
count of 65537. For each linker, the replay checks three ordinary hash
styles with and without section headers, the extended file and both
forms of a GNU-only file with three imports and no exports. An early
terminator hiding the last definition fails with or without sections,
while the count stays at 33. The native loader resolves every exported
name in all fourteen valid definition files.

A separate native comparison used 257 exported labels of different lengths,
assembled together and linked by Bald and GNU ld with each of
`--hash-style=sysv`, `gnu` and `both`. For all six files, each decoded
table found the expected singleton index for every name. In the versioned
fixture, SysV found both `dyn_data` definitions in order 4,1 while GNU
returned 1,4. For the two GNU-only libraries the checker rejected a missing
final bucket, a truncated nonempty chain and a changed symbol extent.
For an additional pair of libraries with three undefined references and
no exports, Bald emitted symoffset 4 and GNU ld emitted 1. Both decoded
to four dynamic symbols including the null row.

In isolated mutations, skipping the bucket check, omitting the bloom
check and taking only the first query candidate each broke a proof and
at least one executable check. The results use the executable reader's
interpretation of the supplied file, names and export policy. They do
not authenticate the sections against an earlier file or determine
which exports the original source intended. Version matching and
cross-library precedence occur separately.
