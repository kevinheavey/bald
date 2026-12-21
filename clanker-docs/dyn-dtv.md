# Dynamic TLS and module ID reuse on x86-64

`verification/DynDtv.lean` models a loader generation, live TLS module
images and a dynamic thread vector (DTV) for each thread. Each load
publishes a fresh generation. A last close invalidates the binding and
advances the generation. Threads can still have stale allocations until
they synchronize or exit. The first access to an absent block installs
the complete PT_TLS template, including its zero-filled tail. Later
accesses retain thread-local writes.

## What Lean proves

The following statements in `Relr.Dynamic.Dtv` cover arbitrary finite
sequences of the model's load, unload, synchronization, access, write
and thread-exit operations.

| Theorem | Guarantee |
| --- | --- |
| `progress` | No slot generation exceeds its thread's observed generation, which never exceeds the loader's generation. |
| `fast_exact` | For a live descriptor, the thread generation check and an untagged DTV slot give exactly the result of looking up the current incarnation. |
| `geometry` | Each current block has the image's length, is aligned and fits in the 64-bit address space. |
| `installed`, `hit` | A cold access publishes the complete image. An existing allocation survives the next access without consulting the allocator. |
| `retired`, `reused` | Close makes the binding unavailable. Synchronization clears the retired slot. Reusing the ID starts with the fresh template even if the address is recycled. |
| `isolated`, `write_isolated` | Access leaves other threads' DTVs unchanged. A write changes only its own thread and module slot. |
| `resolved` | For every successful access, GD and TLSDESC agree on an in-bounds address. Adding the descriptor displacement to TP works modulo 2^64 on either side of TP. |

`decoded` connects a successfully decoded group to its three ELF64 RELA
records (DTPMOD64, DTPOFF64 and TLSDESC), the shared undefined TLS
symbol and the matching provider definition. The replay uses this
decoder and the existing `Tls.template` PT_TLS semantics.

## Composition with the mixed runtime

`DynDtvRuntime.lean` lowers a decoded group to seven absolute-address
`Runtime.Cell` writes. Two words hold the GD pair, two hold the resolver
and argument pointer, and three in the argument object hold the module
ID, offset and generation. Given a valid mixed schedule containing these
cells, `RuntimePlan.physical` proves all seven values can be read back
from `Runtime.loaded` after any lazy PLT call history. `resolved_call`
follows the actual GD or indirect descriptor reads to the current
thread's block. `first_use` proves a first demand after any successful
calls to that group by other threads installs this thread's template.
`cached` proves later calls through the group preserve a populated block
across both access models.

## Lean-linked instruction fields

[The reference linker proofs](../verification/LinkReferenceDynamicDtv.lean)
use the [dynamic TLS consumer certificate](link-tls.md#dynamic-consumers).
For one provider, `Paired` checks that a GD reference and a descriptor
reference to the same symbol occupy the consecutive slots decoded by
`Dtv.decode`. `dynamicAddress` follows their two physical RIP displacements
at any bias. The targets are the runtime plan's GD pair and descriptor.
Given valid installation and a successful demand, the published seven
words and both calculated addresses agree with the current thread block.

`firstDynamic` covers a missing or stale slot. For an in-bounds provider
definition and a valid allocation, the first demand succeeds. The byte
at the definition comes from the current provider's PT_TLS file image or
its zero tail. The loader supplies the live module ID and generation.
These can differ from the witness used to check the DSO at link time.

## Native evidence

With the pinned Lean compiler and a debug build of Bald, run

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceDynamicMain --exe DynDtvReplay LinkReferenceDynamicDtv)
export BALD_LEAN_BIN="$LEAN_PATH"
python3 verification/dyn_dtv.py --linker target/debug/bald-elf
python3 verification/dyn_dtv.py --reference "$LEAN_PATH/LinkReferenceDynamicMain"
```

On Linux x86-64 the two runs link the same GNU as inputs with Bald
and the Lean linker. Each run builds three pairs of DSOs. Each
provider has initialized TLS and over 8 KiB of zero-filled
TLS. The consumer uses GD and TLSDESC without initial-exec references.
The glibc child process disables optional static TLS surplus. It starts
four persistent workers before the first dlopen. Each round loads a new
pair, observes the provider module ID, reads the relocated words and
dynamic descriptor arguments, then lets the workers access both TLS
symbols. Half start with TLSDESC and half with GD. Barriers separate
initial reads, distinct writes and second reads. The child checks the
zero padding and uses dlinfo to observe absent and allocated TLS data.
After both dlclose calls, RTLD_NOLOAD must fail for both objects.

`DynDtvReplay.lean` checks the same four thread pointers and module ID
across all three lifetimes, increasing generations, disjoint live
allocations, 96 observed addresses and each block's first 24 bytes
before and after writes. It carries the unsynchronized DTVs between
rounds. It lowers both groups into the mixed runtime store and uses
the resulting bytes for all GD and TLSDESC demands. Negative tests alter RELA records, descriptor arguments, GOT
words, observed addresses and bytes. Additional checks reject duplicate
loads, stale generation references, invalid placement and out-of-range
accesses.

The reference run also checks each DSO against its object file and
reopens the consumer's input and provider in the replay. It verifies
both instruction pairs, the linker's versioned dependency on the glibc
interpreter for `__tls_get_addr`, and the decoded TLS symbols. Additional
mutations redirect each form of access to the other slot for the same
symbol or remove the resolver's version requirement.

## Assumptions

Loader operations are serialized. The model takes last-close events,
strictly increasing generations without wrap, successful allocator
placements and live descriptor identity as inputs. Slot generations
record logical provenance. The fast-path theorem requires no such tag
in native memory. The replay reads the glibc x86-64 dynamic argument
layout (module ID, offset, generation), checks its consistency and
observes the resolver address. Its ELF fixture uses one direct leaf
provider at a time, unversioned global TLS symbols and immediate PLT
binding. The proofs cover the abstract state transitions. They assume
storage for live blocks is disjoint and do not verify glibc's allocator,
locking, internal DTV capacity, instruction execution or the Rust writer.
The invalid-reference checks belong to the model. Native code never
calls a descriptor after its defining DSO has been unloaded.
