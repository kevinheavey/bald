# Versioned COPY and the provider's own pointers

[Mixed graphs](dyn-runtime-graph.md) extend source selection and byte
transfer to multiple providers, including pointers inside TLS templates.

An x86-64 executable reserves 24 bytes in BSS for `item@CURRENT`. The
provider defines both `item@BASE` and `item@@CURRENT`. A provider function
loads the address of `item` through the GOT. The first eight bytes of the
current object also hold a pointer to `item`.

Which address should the provider return? The executable supplies the
storage for ordinary references, even inside the provider. But copying
from that storage would just copy zeros. The COPY source search must
skip the executable, find the matching provider version, then use the
provider's **already relocated** object bytes.

## Lean guarantees

[DynCopy.lean](../verification/DynCopy.lean) reads the executable's
program headers, dynamic tags, symbol sizes, version requirements,
hashes and relocation rows and checks the provider with the ordinary
DSO reader. The executable and provider may use different local version
numbers. A certificate requires both lookups to succeed and checks the
provider's relocation plan under the executable-first scope.

* `Copy.binding` supplies the two symbol selection witnesses and proves
  that the provider's GOT slot holds the executable address, for any
  permutation of the provider's accepted relocations.
* `Copy.transfer_exact` proves each copied byte comes from the matching
  provider byte up to the lesser of the two sizes. It leaves any suffix
  untouched and preserves every byte outside the destination. This
  holds for arbitrary sizes, including zero and partial pointer words.
* `Copy.bss_tail` derives zeroes in the remaining suffix from the
  file-backed and in-memory extents of the executable's PT_LOAD.
* `Copy.self_pointer` proves that an absolute self-reference at the
  start of the object, with zero addend and at least eight bytes in
  both definitions, points to the executable's copy after transfer.

The checker handles one x86-64 ET_EXEC COPY, one eager PLT call and
one direct leaf provider with a preemptible global data definition.
It excludes protected sources, symbolic self-binding, aliases sharing
the same storage, multiple copies and arbitrary dependency graphs.
The executable PLT call is exercised natively. The theorem covers the
COPY transfer and provider relocations, without modeling the executable's
other loader writes, CPU execution, page mapping or glibc diagnostics.

## Native comparison

[The native test](../verification/dyn_copy.py) uses Bald to link the
executable once per hash style. It replaces the provider without
relinking the executable. The provider reports its GOT pointer and a
separate RIP-relative address of its private source bytes. The latter
lets [Lean replay](../verification/DynCopyReplay.lean) recover the
actual load bias and recheck the plan at that placement. It compares
the resolved pointer and every byte of the destination against glibc
in both forward and reverse model schedules.

The 27 cases combine SysV, GNU and dual hash styles with provider
symbol sizes 1, 7, 8, 9, 17, 23, 24, 25 and 40. The source allocation
remains 40 bytes in every case. Only the symbol's advertised size and
its fill pattern change. The test also rejects six corrupted images
per style, modifying the COPY type, target, addend, symbol index,
destination size and requested version. Only the pristine images
execute.

With the proof modules including DynCopy compiled on LEAN_PATH,
run `python3 verification/dyn_copy.py --linker target/debug/bald-elf`
on glibc Linux x86-64 with GNU as and readelf.
