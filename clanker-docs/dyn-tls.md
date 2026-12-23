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
python3 verification/dyn_tls.py --reference "$LEAN_PATH/LinkReferenceLinker"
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

With `--reference`, the Lean linker makes the files, with a script that puts the GOT words where the replay expects them.
`LinkReferenceCompare` has to accept each file and refuse the damaged ones. The test also compares the bound PLT word with
glibc's `__tls_get_addr`, and changes a resolver, a GOT word, a thread's address and a final byte in the record.

[System links](link-tls.md#the-same-results-without-a-profile) have the theorems about the instructions of any
planned file: the words that they read lead to the variable in the block of the current thread.
For any list of relocations, [`wordsAt`](../verification/LinkReferenceDynamicTlsRuntimeProofs.lean) recovers the words
of an access, including both halves of a GD pair or descriptor, from memory after any PLT calls.

The placement deltas and static resolver identity are observed inputs.
The replay checks their consistency across blocks and sites. The model
assumes the loader's DTV lookup and static descriptor service contracts.
It does not prove glibc's allocator, instruction execution, the Rust TLS
writer, lazy or heap-backed descriptors, or module unload and ID reuse.
