# Versioned DSO groups on 21 ELF targets

[DynPortable.lean](../verification/DynPortable.lean) reads ELF32 and
ELF64 shared objects in either byte order. Each input consists of file
bytes and a load bias. The loader starts at one root and takes the
available DSOs in arbitrary order. It reconstructs the search scope
from the files, then returns a memory image for each reachable object.

## Proofs

* `load_origin` connects every output image to a supplied source. The
  same source supplies its program headers, dynamic strings, version
  tables, dynamic symbols, ordinary relocations and PLT relocations.
  `rows_exact` identifies the complete sequence of rows in a mapped
  table. `load_wire` gives the file offset calculation for each executed
  or deferred row and recovers its site, opcode, symbol and addend.
* `version_exact` ties each admitted version word to an alias in that
  object's namespace or to a reserved word. The reader follows relative
  links through definitions, requirements and auxiliary records. It
  checks names, version hashes, alias uniqueness and inheritance.
* `hash_order` proves the exact set and chain order of public matches.
  The loader validates both hash tables when present and prefers GNU
  order. SysV hash words use eight bytes on s390x and four elsewhere.
  GNU-only files need a matching SHT_DYNSYM for an independent count.
  The ELF32 bloom test uses 32-bit words from the file. `bloom_exact`
  proves that the physical bloom gate preserves every candidate of the
  shared [chain model](dyn-hash.md).
* `load_sound` gives [breadth-first discovery](dyn-dependencies.md),
  unique identities, ABI compatibility, address separation and a named
  provider for every strong version requirement. For every output it
  proves the [ABI word equations](dyn-abi.md) against the symbols in
  that scope and preservation of every byte outside the writes.
  `loadWith_sound` also applies to the first pass that defers
  [PowerPC64 ELFv1 and SPARC V9 PLT updates](dyn-special.md).

These results quantify over successful runs of the Lean decoder. They
do not assert that every ELF accepted by an OS loader passes the
decoder. The group operation uses exact SONAME identities, a fixed
set of input files and eager ordinary word relocations. Its scope
ends at the resulting memory images. It does not execute constructors
or enforce OS page permissions. TLS, IFUNC and COPY need their own
execution models. The portable group loader rejects these symbol types
or opcodes.

## Bald matrix

With the Lean modules on LEAN_PATH, run

```sh
python3 verification/dyn_portable.py --linker target/debug/bald-elf
```

[The generator](../verification/dyn_portable.py) uses the production
architecture probe and Bald to link five shared objects per target and
hash style. Two providers each export a hidden `item@V1` and a default
`item@@V2` with distinct payloads. Both import a pointer to the same
leaf plus three. The two roots reverse the order of DT_NEEDED and import
the old address minus seven and the current address plus five.

[The replay](../verification/DynPortableReplay.lean) checks both orders,
the two versioned values, visibility, both leaf pointers and unchanged
data. SysV, GNU and dual hash files give 126 graph loads across the
21 [Bald targets](dyn-abi.md). Negative controls cover missing and
duplicate dependencies, overlapping loads, broken version hashes, an
unprovided version with a correct hash, empty SysV buckets and missing
GNU bloom bits.

## Live glibc comparison

The optional [QEMU driver](../verification/dyn_portable_live.py)
loads each root with dlopen, obtains four actual load biases using
dlinfo and looks up exports through dlsym and dlvsym.
[Lean](../verification/DynPortableLive.lean) replays the same files at
these biases and compares 16 observations per graph. These include
export addresses, the relocated root and provider pointers and all
payload words. Both orders and three hash styles give 78 graph loads
on native x86-64 and on emulated i386, ARM hard float, AArch64, RISC-V 64, LoongArch64, PPC32,
PPC64 LE ELFv2, PPC64 BE ELFv1, SPARC64, s390x, m68k and SH-4 LE.
[Additional execution tests](dyn-guest.md) run the remaining eight targets
with a freestanding loader and run five of those through cross-built glibc
startup loaders too. [Mixed relocation](dyn-parity.md) adds COPY, TLS,
callbacks and lazy calls to the comparison.

```sh
python3 verification/dyn_portable_live.py --linker target/debug/bald-elf \
    --sysroots "$BALD_PORTABLE_SYSROOTS" --clang "$CLANG"
```

Use a full path to Clang with an adjacent ld.lld and a Debian cross
installation whose root contains `bin/qemu-*` and `<triple>/lib/`.
The test used LLVM 22 and Debian 13 packages extracted under a common
prefix, with `BALD_PORTABLE_SYSROOTS` pointing at its `usr` directory.
The packages were `qemu-user`, the twelve
`libc6-{i386,armhf,arm64,riscv64,loong64,powerpc,ppc64el,ppc64,sparc64,s390x,m68k,sh4}-cross`
packages, `binutils-{powerpc,powerpc64,sparc64,s390x,m68k,sh4}-linux-gnu`,
`cpp-14-sh4-linux-gnu`, `gcc-14-sh4-linux-gnu`, `libisl23` and `libmpc3`.
GNU tools or LLVM build the observer. Bald links every DSO under test.
