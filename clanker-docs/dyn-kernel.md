# Linux mapping, TLS allocation and GSCOPE waiting

This layer checks the operations that supply memory to the
[mixed loader](dyn-runtime-graph.md) and [unified process](dyn-unified.md).
It also connects the wake syscall in [glibc lazy binding](dyn-glibc.md)
to the thread waiting for a lookup to finish.

## Resident bytes

[DynKernelC](../verification/DynKernelC.lean) specifies the observable
results of Linux `elf_map`, `padzero` and `elf_load` with 4 KiB pages.
A trace records the address hint, file mapping, optional trim of the
initial reservation, partial-page clear and anonymous extension. The
chosen page may differ from the requested page.

[DynKernel](../verification/DynKernel.lean) interprets those operations
on memory in which an unmapped byte is distinct from a zero byte.

* `file_range` covers file offsets, page rounding and the initial
  reservation, including a reservation larger than the segment.
* `map_error`, `clear_error` and `brk_error` cover failed mappings,
  zeroing and anonymous allocation. On a failed partial-page clear a
  writable load returns EFAULT. A read-only load continues. The proof
  of zero contents requires a successful clear.
* `bounds` checks nonwrapping arithmetic. `segment` gives the exact
  value of every resident byte after a successful load, including pure
  BSS. `realized` connects that result to `Mapping.loadedByte`.
* `scheduled` checks the effect of every other segment on that byte.
  [DynKernelGroup](../verification/DynKernelGroup.lean) extends the
  argument to every file in the group. `accepted` and `checked_bounds`
  derive the premises from an executable page and placement check.
  A successful check rules out any other segment's page operation
  touching a live byte, including overlaps caused by page rounding.
  This is conservative for ELF files with intentionally shared pages.
* `placement`, `memory_eq` and `execution` hold for any permutation of
  the whole group's load segments. They start with arbitrary VM contents.
  The projection exposes only PT_LOAD bytes and uses zero elsewhere.
  Relocation and any call history give the same memory as
  `Runtime.Group.mem`. The [mixed replay](../verification/DynRuntimeReplay.lean)
  uses the reversed segment plan at measured biases.

[The Linux source checker](../verification/dyn_kernel.py) parses three
function bodies with pycparser. It generates a temporary Lean program
from their abstract syntax trees and proves extensional equality with
the functional specification. It checks the axioms of those three proofs.
Separately it compiles the same C bodies with their page macros and
controlled VM results and compares 1,344 success and failure traces.
[The native check](../verification/dyn_kernel_native.py) runs eight
Bald-linked ET_EXEC and PIE programs without an interpreter. The entry
code emits the bias and every PT_LOAD byte before any library startup.
Lean compares the 80,350 resident bytes and rejects 16 altered reports.

The source proof assumes the extractor, C types and casts, supplied
macros, and the modeled effects of the VM primitives. It excludes
diagnostic logging. The group schedule models successful file and
anonymous mappings at known addresses with no outstanding reservation.
Linux maps the initial program and interpreter. The same abstract
page operations on DSOs do not establish that glibc invokes Linux's
ELF entry code for those objects. ASLR choice, access controls, page
faults, page tables and kernel VM implementation are outside this proof.

## Dynamic TLS storage

[DynAlloc](../verification/DynAlloc.lean) models the x86-64 glibc
allocation interface. It tracks the requested length, raw malloc
pointer, rounded address and owner triple of thread pointer, module ID
and generation. `overflow` proves exactly when over-allocation wraps.
`placement` shows alignment and containment for an admitted allocation.
`isolation` covers every heap reachable by allocation and release,
including the reserved padding. `returned` identifies the pointer
required for release and all remaining owners. `install` derives GD
and descriptor address agreement for a DTV miss from the heap
invariant. [The unified proof](dyn-unified.md) connects those changes
to module retirement, stale entries, synchronization and thread exit.

[The source projection](../verification/dyn_alloc_source.py) generates a
second Lean function from glibc's `allocate_dtv_entry` syntax tree. It
proves equality of the optional allocation request and both return
pointers for arbitrary model inputs. The ABI projection uses unsigned
64-bit addition, 16-byte max alignment and mathematical rounding inside
a valid allocation. It treats malloc as an input and omits allocator
accounting hooks. [The native driver](../verification/dyn_alloc.py) also
compiles the routine with a controlled malloc result for 288 cases
including null pointers, overflows and non-power-of-two alignments.

Four live worker threads access seven Bald DSOs at alignments from
8 to 65,536 bytes. The driver reads both DTV pointers, checks 8,216
bytes per block and tests independent writes. The Lean replay checks
all 28 live allocations. The release, duplicate owner, overlap, interior
pointer and double release controls run on the model. Reading the
stored free pointer does not observe the instant of an actual free or
verify malloc internals.

## Global-scope handshake

[DynFutex](../verification/DynFutex.lean) models one active reader and
one waiter serialized by the glibc stack-list lock. The mark, atomic
compare-and-wait, exchange and wake can be separated by arbitrary
legal steps, including spurious returns. `reader` matches the checked
x86-64 release instructions and wake arguments. `handshake` proves
that a waiter cannot return while the reader owns the scope. A sleeping
waiter either still has the flag marked or has a pending wake. Once the
release and any owed wake finish, the waiter has a path to completion
in at most two of its own steps. This is a reachability bound. It does
not force the scheduler to run that thread.

[The waiter driver](../verification/dyn_futex.py) compiles glibc's
`__thread_gscope_wait` against two controlled thread lists, a pthread
mutex and real private futex operations. It runs 64 cases covering
an already released reader, a release before entering the kernel, a
blocked waiter and injected spurious returns. The driver checks both
list branches and requires a real kernel wake. The comparison assumes
the Linux compare-and-enqueue and wake contracts and the chosen atomic
ordering. It does not prove the kernel scheduler or futex implementation.

## Reproduction

The normal build checks the permanent Lean modules. The native image
suite runs the host VM and TLS probes. To include the extra source
checks install pycparser, GNU binutils and a C compiler, then supply
the exact input files below. Each driver rejects a different SHA-256
digest. The source files and generated C experiments stay outside the
repository.

```sh
d=$(mktemp -d)
linux=https://raw.githubusercontent.com/gregkh/linux/v6.18.64
glibc=https://raw.githubusercontent.com/bminor/glibc/glibc-2.41
export BALD_LINUX_BINFMT="$d/binfmt_elf.c"
export BALD_GLIBC_TLS_SOURCE="$d/dl-tls.c"
export BALD_GLIBC_WAIT_SOURCE="$d/dl-thread_gscope_wait.c"
curl -fsSL "$linux/fs/binfmt_elf.c" -o "$BALD_LINUX_BINFMT"
curl -fsSL "$glibc/elf/dl-tls.c" -o "$BALD_GLIBC_TLS_SOURCE"
curl -fsSL "$glibc/sysdeps/nptl/dl-thread_gscope_wait.c" -o "$BALD_GLIBC_WAIT_SOURCE"
scripts/check-relr-proof.sh --dynamic
```
