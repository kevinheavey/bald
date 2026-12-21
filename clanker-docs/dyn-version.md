# Reading versioned ELF symbols

A client can request version V1 at index 3 while a library defines V1
at index 2. Each file has its own index space. The name bytes join
the two sides. The provider named by a version requirement also matters
when an earlier library interposes the symbol.

[DynVersion.lean](../verification/DynVersion.lean) reads the dynamic
directory, file-backed load mappings, string table and dynamic symbol
count. The version reader itself needs no section headers.

## What Lean proves

`Relr.Dynamic.versions_physical` connects the following properties
through a single witness for every successful read under the checked
load layout.

* Each dynamic symbol has exactly one version slot. With DT_VERSYM,
  slot i reads two bytes at its virtual address plus 2i. Slot zero is
  local. Without the tag the null symbol is local and all other symbols
  are unversioned globals.
* Every named slot has a unique alias matching the low 15 bits. The
  local list identifies raw zeros, the legacy list identifies masked
  index 2, and the hidden global list identifies 0x8001 (`foo@`).
  A definition uses the high bit of the VERSYM word. A requirement
  uses the high bit of vna_other, independently of VERSYM. This follows
  [glibc's version map](https://github.com/bminor/glibc/blob/release/2.41/master/elf/dl-version.c)
  and [relocation lookup](https://github.com/bminor/glibc/blob/release/2.41/master/elf/do-rel.h).
* Each alias has a header reachable from DT_VERDEF or DT_VERNEED by
  following the file's next links within the advertised header count.
  Conversely, every mapped reachable nonbase definition and every
  auxiliary ordinal under a mapped reachable requirement header has
  an alias.
* A definition's index, hash and flags agree with its Verdef bytes.
  `VersionTable.verdaux` follows vd_aux then exactly i links for each
  ordinal below vd_cnt. Ordinal zero supplies the definition name.
  Every remaining ordinal supplies the corresponding parent name.
  Each parent names a definition whose rank is strictly lower, ruling
  out cycles while allowing forward references in file order.
* `VersionTable.vernaux` relates the provider to its Verneed header.
  Following vn_aux and the linked Vernaux rows gives the version's
  index, hidden bit, hash, flags and name at the exact ordinal.
  For both auxiliary lists the zero next link occurs precisely at the
  last ordinal. Names agree through the terminating zero in the string
  table.
* The returned definitions and mandatory and weak requirements account
  exactly for all decoded aliases, including versions with no symbol
  uses. Alias indices and provider/name pairs are unique.

[DynContract.lean](../verification/DynContract.lean) starts from the
physical Vernaux, including a request with no live symbol uses.
`version_contract` proves that a mandatory need has an actual same-name
Verdef in the selected dependency under strict checking. `version_compat`
allows the glibc compatibility exception when the provider has no
DT_VERDEF. Both account for dependency name rewrites. [Symbol lookup](dyn-resolve.md)
checks the separate question of which definition supplies the address.

## Reader domain

The reader handles GNU ELF revision 1, including gaps between all four
record types and links across separately mapped ranges. Each record
must be file-backed. It checks record disjointness, link bounds and
termination, unique indices and the SysV name hashes. Verdef accepts
BASE, WEAK and their combination. A BASE record must use index 1.
Vernaux accepts WEAK. Named aliases use indices 2 through 32767. Other
flag bits are outside the GNU subset. Parent names describe inheritance,
without adding lookup alternatives to a named request.

These results relate aliases to records reachable under the advertised
counts. The reader supplies the initial checks on header revisions,
span separation and link bounds. The hash function implements the
ELF SysV arithmetic. The theorem assumes the supplied symbol count,
string table and mappings.

## Tests

The module checks both consecutive and padded records. One synthetic
image puts all auxiliary records in a second mapping, with a different
virtual-to-file translation, a child before its parent, a weak BASE
record and different hidden bits in VERSYM and Vernaux. The checks
exercise unknown and cyclic parents, faulty links, invalid names,
indices, flags, missing aliases and inconsistent counts.

[Native replay](../verification/dyn_version_native.py) links an assembly
input with Bald's GNU and LLD drivers, GNU ld.bfd and both version-script
modes of the [Lean linker](link-dynamic.md#version-definitions-and-imports).
glibc reads the old, new and default aliases via dlvsym and dlsym. [Lean](../verification/DynVersionReplay.lean)
checks the hidden global, the two versioned definitions, the empty
version's weak flag and the exact parent lists. GNU output contains two
parents for C in the order A then B. LLD accepts one parent in the
script and omits the dependency on disk.

A client also takes the address of `bar`. The library defines `bar@`
with version word `0x8001`. Both Lean modes reject the unresolved bare
request with `-z defs`. An open shared link keeps it undefined. The
[host check](link-dynamic.md#host-provided-definitions-in-plugins)
and a real `dlopen` both select the executable's `bar` at value 42.
Looking up the library's own definition directly still gives 33.

Run `scripts/check-relr-proof.sh --dynamic` on glibc Linux x86-64.
