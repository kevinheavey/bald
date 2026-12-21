# x86-64 static TLS

[Mixed graphs](dyn-runtime-graph.md) install relocated templates with
versioned symbols. [Dynamic TLS](dyn-dtv.md) covers allocation, unload,
module ID reuse and lazy descriptors.

The Lean model in `verification/DynTls.lean` uses a block per live
(thread pointer, module ID) pair. It checks that the blocks are disjoint,
fit below their thread pointers and use positive IDs. For a block at
`TP - delta`, the relocation words are computed modulo 2^64.

| Relocation | Word or pair |
| --- | --- |
| DTPMOD64 | Module ID |
| DTPOFF64 | TLS symbol value + addend |
| TPOFF64 | TLS symbol value + addend − delta |
| TLSDESC | Static resolver address, TPOFF64 result |

In `Relr.Dynamic.Tls`, `template_size` and `template_exact` prove that the
PT_TLS template copies exactly the file prefix and zero-fills the tail.
`initialized` proves that installing the entire layout leaves every block
equal to its template. `isolation` proves that for any sequence of in-bounds
writes, the contents of a block are unchanged by removing all writes to
other threads or modules. `addresses` proves that the general-dynamic,
initial-exec and static descriptor computations agree for every live
offset, including wrapped addends.

`DynTlsElf.lean` handles an eager consumer with direct, unversioned leaf
providers and global TLS definitions. It checks the hash tables, symbol
indices, PT_TLS mapping and alignment, and the single external PLT entry
for `__tls_get_addr`. It accepts consecutive groups of four RELA records,
one group per imported symbol, addressing five adjacent words. `checked`
relates each group to its physical RELA records and a definition selected
in DT_NEEDED order. `relocated` combines this with the address theorem
for any thread with the providers installed and in-range symbol offsets.

## Native replay

With the Lean modules built and on LEAN_PATH, run from the repository root

```sh
python3 verification/dyn_tls.py --linker target/debug/bald-elf
python3 verification/dyn_tls.py --reference "$LEAN_PATH/LinkReferenceDynamicMain"
```

On Linux x86-64 with GNU as and glibc, the test builds two providers and
one consumer with the requested linker. A fresh process loads the consumer, reads the 20
relocated words and queries glibc for module IDs and per-thread TLS bases.
Four concurrent workers use all three access paths for four symbols. Two
barriers separate reading, writing thread-specific values, and observing
final bytes. `DynTlsReplay.lean` compares 48 addresses and all 24 bytes
per block before and after the writes. Eight controls exercise wrong
relocation types, a symbol index, an addend, a site, the PT_TLS file size,
duplicate IDs and reversed scope.

For Lean-linked inputs, [the replay](../verification/DynTlsReplay.lean)
reconstructs the link from the object and both providers. It substitutes
glibc's module IDs and TP offsets for the placement witnesses and checks
the result again. It also compares the bound PLT word to the host's
`__tls_get_addr`, then interprets all twelve patched operands in the
relocated image for each thread. Further controls damage the observed
resolver slot, GOT words, a thread address and the final bytes.

[The runtime checker](../verification/LinkReferenceDynamicTlsRuntime.lean)
handles arbitrary ordering of TLS, ordinary and PLT requests. It checks
the width of each write and reopens the provider files under the supplied
placement. [The proofs](../verification/LinkReferenceDynamicTlsRuntimeProofs.lean)
recover the value of each GOT word in modeled memory, including both
halves of a TLSDESC. The RIP displacement and these words yield the
selected thread's address after every modeled PLT history. At that
address the loader installs exactly the provider's byte or a zero.
Only writes in that thread and module can change the observed byte.

The placement deltas and static resolver identity are observed inputs.
The replay checks their consistency across blocks and sites. The model
assumes the loader's DTV lookup and static descriptor service contracts.
It does not prove glibc's allocator, instruction execution, the Rust TLS
writer, lazy or heap-backed descriptors, or module unload and ID reuse.
