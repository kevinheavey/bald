# Mixed relocation graphs on x86-64

Consider a program that copies an object from a shared library. The
object contains a pointer to itself, a pointer to a symbol from another
library and a pointer to local data. After loading, the first pointer
must address the copy in the executable. The second must reflect the
group's lookup order. The third must include its original library's
load bias. A TLS initializer may also point at that same executable copy.
A later lazy call must leave all of these pointers alone.

[Runtime.check](../verification/DynRuntimeElf.lean) accepts a main image,
a list of available files in any order and a configuration. The
configuration supplies thread and module placements, a descriptor
service address, resolver answers and the binding policy. The model
uses absolute addresses in a single memory. The number of files,
dependency edges, relocation records and calls is unbounded.

## From files to memory

1. [Mixed.image](../verification/DynMixedElf.lean) reads each ELF64
   object, dynamic directory, symbols, hash chains and versions.
   `Runtime.graph` proves exact breadth-first reachability from DT_NEEDED
   and supplies a provider for each mandatory version.
   `Mixed.size_physical` ties st_value and st_size to the same mapped
   dynamic symbol record. Only discovered
   objects enter the scope. A shared dependency appears once. A cycle
   does not require duplicating a file.
2. The reader decodes RELR, RELA and JMPREL, checks writable destinations
   and protects table ranges. It checks the RELACOUNT prefix. Ordinary
   relocations use the full lookup scope, while COPY searches the tail.
   `Runtime.complete` relates every record in every reachable file to
   a cell in the matching position of its batch and to the bytes there
   after any call history. Conversely, `Runtime.provenance` traces each
   cell to a reachable object and either a valid packed site or the file
   offset of its ELF64 relocation record. [Emit.emittedEffects](dyn-emit.md) connects
   an emitted subrange of RELA or JMPREL to those cells.
3. [Runtime.provider](../verification/DynRuntime.lean) describes the
   provider image before COPY. `scheduled` gives exact readback in any
   permutation of the disjoint writes for fixed source bytes and answers.
   `preserved` covers every other byte. Resolver effects and the initial
   provider snapshot must be established before permuting the writes.
4. [Runtime.copy_record](../verification/DynRuntimeEffects.lean) gives
   the selected provider, destination and byte equation for each COPY
   record. The smaller symbol size determines how much to transfer.
   Remaining bytes retain their mapped values. `copied` specializes the
   result to a relocated pointer at any complete offset inside the copy.
5. `Runtime.symbol_record` connects a successful external lookup for
   R_X86_64_64, GLOB_DAT or JUMP_SLOT to the selected type and the final
   bytes. A marked PLT addend locates a jump instruction and contributes
   zero to the target. The reader checks the marker against the declared
   PLT bounds. It models GOT binding with no optional text rewriting.
   IRELATIVE uses the bias plus the record addend as resolver address.
6. [Group.blocks](../verification/DynRuntimeTls.lean) copies the relocated
   PT_TLS prefix from initial memory and zero-fills the tail. `pointer`
   shows that a complete relocated pointer survives installation.
   `tls_record` connects DTPMOD, DTPOFF, TPOFF and static TLSDESC words
   to the installed block and the corresponding address equations.
   [Dynamic allocation](dyn-dtv.md) uses a separate generation model
   whose descriptors and argument words are stored in the same cell format.
7. [Runtime.lifetime_exact](dyn-lifetime.md) reads callback pointers from
   group memory and orders the reachable files, with a path witness for
   exceptions inside cycles. `Runtime.bind` proves that appending a first
   successful lazy demand is exactly one physical slot patch. Sequential
   cached calls use the first answer. Uncached calls leave the initial
   trampoline in memory. [Concurrent.interleaved](dyn-concurrent.md)
   handles racing publications across slots with a shared resolver state.

## Independent execution

[The generator](../verification/dyn_runtime.py) links a freestanding
ET_EXEC with two versioned providers. Both depend on the same versioned
leaf. Each provider exports one 24-byte object with the three pointers
above, a 16-byte TLS definition with an initialized pointer and a GNU
IFUNC. The providers use packed relatives and the executable uses
marked PLT entries. The startup stub calls its init array and passes
control to glibc's finalizer on shutdown.

[The replay](../verification/DynRuntimeReplay.lean) gets the thread
pointer and three library biases from the process. It checks the
resolver and implementation instruction sequences and computes the
two module placements from DT_NEEDED order. It compares 37 fields per
run, including the placement inputs. It observes both GOT slots before
use, after the first call and after another call. The TLS pointer
observations require the post-relocation templates. Both dependency
orders run with ordinary lazy binding, LD_BIND_NOW and LD_BIND_NOT.
The controls change each trace field, swap policies, alter PLT and
RELR records and substitute a duplicate library.

## Scope of the result

The general statement is conditional on successful admission. This path
uses x86-64, canonical SONAME identities, a fixed lookup scope, strict
mandatory versions and nonoverlapping load images and reservations.
Mixed lookup rejects ambiguous symbol metadata. The sequential image
uses supplied answers for resolver calls. The concurrent model specifies
atomic effects and assumes atomic slot accesses. Dynamic TLS and
lifetime proofs take allocation and lifecycle events as inputs. They
compose through memory and checked callback plans. These results do
not infer arbitrary callback behavior or glibc's implementation from
machine code. [Instruction execution](dyn-machine.md) derives effects
for supported resolver and callback bodies. [The unified process](dyn-unified.md)
checks physical TLS, call and lifetime events in one history.
[Cross-architecture mixed groups](dyn-parity.md) extend the
[portable loader](dyn-portable.md) to COPY, TLS, PLT and callbacks.
