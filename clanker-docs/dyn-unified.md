# Interleaving binding, dynamic TLS and library lifetimes

[DynUnified](../verification/DynUnified.lean) combines the
[concurrent binding](dyn-concurrent.md), [dynamic TLS](dyn-dtv.md) and
[reentrant lifetime](dyn-lifetime.md) machines.
[DynUnifiedAlloc](../verification/DynUnifiedAlloc.lean) adds the
[dynamic TLS allocator](../verification/DynAlloc.lean) and a single byte
address space. [DynUnifiedElf](../verification/DynUnifiedElf.lean) connects these
transitions to the checked ELF group and the kernel mapping schedule.
The strongest entry point for ELF-sourced histories is
`Relr.Dynamic.Unified.Physical.interleaving`.

## What a successful run means

A process starts with no handles, mappings or allocations. A finite
input can alternate handle acquisition, release, callback resumption,
mounting a package, lazy fixup phases, GD and TLSDESC demands,
thread-local writes and thread exits. A package ties a TLS module
incarnation to a lifetime owner, its relocation cells and its shared
resolver state. Multiple modules can coexist. The allocator input to a
demand is the original malloc result, ignored on a hit.

The theorems below are in `Relr.Dynamic.Unified`. They quantify over
arbitrary accepted histories, including prefixes ending inside calls.

| Theorem | Guarantee |
| --- | --- |
| `history`, `prefix_history`, `interleaving` | Projecting out the loader commands gives a safe lifetime run. Every live frame matches its DTV image and has a permitted concurrent binding trace. At every event the pre-state and post-state satisfy these invariants, and the event has its specified effect. |
| `installed`, `fixup`, `Frame.published` | A new incarnation starts cold. A fixup advances the selected frame's machine by one legal call phase. Lazy publications preserve all seven words in every covered GD and dynamic TLSDESC plan. |
| `interlock`, `retired` | A release must retain the owner of any unfinished call. Finalizers may still use the frame while callback work is pending. At queue drain the sweep keeps precisely the previously mounted frames still held by a root. Every removed frame was idle and every access through its ID fails. |
| `physical_owner` | With a certified catalog, every remaining frame at rest has an open root, a dependency path to its owner and the owner's physical lifecycle hooks. |
| `Backed.execution`, `Backed.history`, `Backed.interleaving` | Erasing allocator inputs leaves the same successful mixed execution. All raw allocations are safe and pairwise disjoint. The outstanding heap and DTV slot locations, generations and lengths agree in both directions, even for unloaded modules. The coupled invariant holds on both sides of any step. |
| `Backed.miss`, `Backed.disjoint` | A cold demand installs the complete template at the checked glibc placement. Different thread/module slots cannot overlap, even across generations. |
| `Backed.cell_bytes`, `Backed.thread_bytes`, `Backed.shared_demand` | One address space contains the relocation cells of all frames and the TLS heap. The descriptor words read from it select the same in-bounds byte by GD and TLSDESC. The byte in post-state memory at that address equals the corresponding byte of the thread's block. |
| `Backed.retire`, `Backed.exited` | Unloading invalidates access but leaves stale per-thread storage intact. A thread's next synchronization releases its obsolete allocations before any replacement. Thread exit releases precisely that thread's remaining allocations. |

`Backed.step` checks separation between frames, between all relocation
cells and raw allocations, and the 64-bit upper bound. This includes the
indirect descriptor arguments and any allocator alignment padding.
The global memory view uses zero outside the tracked ranges. Only the
relocation cells and the reserved TLS storage have specified contents.

## Connecting the state machine to ELF inputs

`Physical.build` starts with a checked `Runtime.Group`. It finds the
provider's PT_TLS header, module and alignment. It decodes the selected
three consecutive RELA records and checks the winning TLS definition
against versioned lookup in the group's actual scope. It verifies
the existing GD pair and 16-byte descriptor in the relocation batches,
then expands the descriptor into two words plus its three indirect
argument words. An optional host address fills a missing lazy service
target while retaining its PLT stub. Other cells retain their original
order and actions. The combined cells must pass the range checks.

* `Physical.Bundle.selected` and `complete` give the symbol and RELA
  evidence and the expansion of every lowered record in the group.
* `Physical.Bundle.mapping` applies the
  [kernel group theorem](../verification/DynKernelGroup.lean).
  Any permutation of the admitted PT_LOAD page schedules yields the
  same projected input bytes. The TLS template reads the relocated
  prefix of this memory and zero-fills the tail through p_memsz.
* `Physical.history` and `interleaving` require each mount to use a
  bundle and its module ID. They recover such an origin for every live
  frame on both sides of every event. The concurrent image starts from
  the post-relocation VM bytes and the descriptor is published in the
  shared address space.
* `Physical.first_read` proves that a cold access installs the whole
  relocated template in the heap. It identifies the addressed byte as
  either the corresponding relocated byte or zero, for every admitted
  order of the VM page schedules.

This constructor specializes one GD and TLSDESC group with a PT_TLS
image whose first byte is aligned. The kernel guard checks that the
page operations for one segment do not touch another segment's resident
bytes. A failed guard gives no equivalence result for that load.

## Native comparison

With the Lean modules built and on LEAN_PATH, run

```sh
python3 verification/dyn_unified.py --linker target/debug/bald-elf
```

The [driver](../verification/dyn_unified.py) assembles and links four
Bald DSOs and runs them in one Linux x86-64 glibc process with optional
static TLS surplus disabled. The [Lean replay](../verification/DynUnifiedReplay.lean)
reads those files, derives the dependency graph and hook addresses,
checks the IFUNC selection and implementation bytes, decodes the TLS
relocations and builds a mixed schedule containing the dynamic descriptor
and argument using `Physical.build`. It executes a reversed kernel mapping
schedule and checks a relocation in the provider's .tdata. It compares observed slots and TLS values against the common
memory in `Backed.run`.

1. Two persistent workers access the same TLS definition in opposite
   GD/TLSDESC orders. Each new block contains a relocated pointer to the
   IFUNC ticket counter and 8,200 zero-filled bytes after the initialized
   prefix. The workers write different values and enter the same lazy
   IFUNC resolver. Both invocations wait after taking distinct tickets.
2. A side object's constructor reopens the client, accesses and writes
   the main thread's TLS and closes the duplicate handle. The side object
   is then closed while both resolvers are still waiting.
3. One resolver publishes. A third caller hits its result before the
   second resolver publishes a different target. The final hit, counter,
   GOT words and thread-local values are compared after publication.
4. The client's destructor reads TLS during the last close. RTLD_NOLOAD
   checks that all three transient objects are gone. The experiment
   repeats for three incarnations of the same module ID, covering both
   publication orders.

The replay rejects 24 altered descriptor, counter, GOT, callback, return,
TLS address and data fields. Separate controls reject premature
publication, last release during a fixup, stale references, overlapping
frame ranges and allocations overlapping another block or a descriptor.
The final thread exits are model steps. The replay checks that they leave
an empty heap.

## Scope of the result

The input supplies loader serialization, call phases, successful mapping
biases, raw allocator results and fresh generation numbers. The last-close
guard is a caller discipline for this model. It makes no claim that
glibc rejects an unsafe close during execution. A package groups cells
with one TLS provider lifetime. The fixture keeps the consumer and
provider together through the final close. Different packages have
independent resolver state, and lookup plans are fixed for an incarnation.
Mounting the package is an explicit event after retaining its owner.

The native replay takes the external GD service address, dynamic resolver
entry, argument address and generation from the live process. It uses the
mixed reader's temporary static TLS layout to check the ELF group and
symbol offsets, then substitutes the physical dynamic TLS plan. The
fixture's 16-byte alignment makes the malloc pointer equal to the TLS base.
The model checks allocation placement and reclamation. The comparison
does not observe every glibc malloc or free. It tests concrete callback
and resolver behavior without claiming a machine-code refinement for
arbitrary callbacks, the scheduler, malloc or the entire loader.
