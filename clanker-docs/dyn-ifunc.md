# Eager x86-64 indirect function binding

[Concurrent binding](dyn-concurrent.md) models shared resolver effects
and races. [Mixed graphs](dyn-runtime-graph.md) combine IFUNCs with
versioned COPY, TLS, lazy calls and callbacks.

A client can have an STT_FUNC import that binds to STT_GNU_IFUNC in
one release of a library and an ordinary function in the next. The type
of the winning definition determines whether to invoke a resolver.

[DynIfunc.lean](../verification/DynIfunc.lean) models a resolver answer
as a function of the client's relocation site and the resolver's process
address. Two slots targeting the same resolver may get different answers.
`dispatch_sound` proves the selected definition and the choice of
direct address or resolver invocation. Let B be the client bias, S the
selected definition's process address and A the RELA addend.

| x86-64 row | Result modulo 2⁶⁴ |
| --- | --- |
| RELATIVE | B + A |
| IRELATIVE | Resolver answer at (B + A) modulo 2⁶⁴ |
| 64 | Either S or the resolver answer at S, plus A |
| GLOB_DAT, JUMP_SLOT | Either S or the resolver answer at S |

The last two kinds require zero addends. Only a selected type 10 invokes
a named resolver. IRELATIVE has no symbol index and bypasses lookup.
The implementation stages each resulting word for the byte writer.
`effects` proves one visit per admitted word, the dispatch and value
relation at each word, and preservation of every byte outside those
words, for any permutation of stores with the same resolver answers.

[DynIfuncElf.lean](../verification/DynIfuncElf.lean) reads x86-64 ELF
files using the existing dynamic directory, hash index, version
reader and active hash order. `origin` ties each candidate and its type
to one dynsym slot. `loaded` ties the effect theorem to the accepted
files, DT_NEEDED order and physical version metadata. The admission
check requires executable mappings for IFUNC and IRELATIVE resolvers,
file-backed writable target words and mandatory provider versions.

## Scope

This is a separate eager-binding certificate for a client and an ordered
list of uniquely named direct providers, with no further dependencies or
relocations in the providers. It covers global default-visible symbols,
defined IFUNCs, imports resolved by lookup, and RELA and PLT RELA tables.
It assumes stable lookup metadata, the supplied biases, and a resolver
answer per site. It does not model resolver code, side effects,
initialization order, recursion, lazy dispatch, or changes to answers
caused by changing the invocation order. The executable reader supplies
the decoding of the relocation records. The general graph checker
continues to have its own symbol and relocation domain.

## Native comparison

[The fixture](../verification/dyn_ifunc.py) links one client and two
versions of a library with Bald. One exports IFUNC definitions of
`dyn_choose@OLD` and `dyn_choose@@NEW`. The replacement exports
ordinary functions with those same versions. The unchanged client also
contains a local resolver. Each resolver executes an eight-byte LEA
and RET and returns the implementation immediately following it.

In fresh glibc processes the PLT, GOT and local calls return 42, 7, 99
and then 52, 17, 99. [Lean replay](../verification/DynIfuncReplay.lean)
compares all six loaded words in forward and reversed store order,
including an absolute pointer with addend 7, the local IPLT pointer
and the IRELATIVE slot. It checks which sites require invocation in each
run. Five corruptions per run alter the resolver address, IRELATIVE
symbol index, site separation, relative prefix count and version name.

Run `python3 verification/dyn_ifunc.py --linker target/debug/bald-elf`
on glibc Linux x86-64 with DynIfunc and DynIfuncElf on LEAN_PATH.
