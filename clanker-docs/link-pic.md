# Static x86-64 GOT and PIE links in Lean

The [reference linker](link-reference.md) detects GOTPCREL inputs,
including archive members. It uses the [PIC front end](../verification/LinkPic.lean)
for these links and for `-static-pie`. The ordinary static and incremental
readers still reject relocation codes they cannot lower.

## Try a static PIE

Build `ref` as in the [run instructions](link-reference.md#run-it).
In a fresh directory on Linux x86-64, run

```sh
as --64 -o start.o <<'ASM'
.globl _start
_start:
    mov answer@GOTPCREL(%rip),%rax
    mov answer@GOTPCREL(%rip),%rcx
    mov (%rax),%edi
    add (%rcx),%edi
    mov $60,%eax
    syscall
.data
.globl answer
answer: .long 21
ASM
"$ref" -o pie -static-pie --no-relax start.o
"$ref" --check pie -static-pie --no-relax start.o
readelf -lW -dW -rW pie
./pie
echo "$?"  # 42
```

Both loads use one eight-byte slot. Omit `--no-relax` to let the linker
turn eligible loads into LEAs. If there are no moving pointers left,
the ELF entry is the requested function and there is no bootstrap or
RELR table. Omit `-static-pie` for an ordinary fixed-address executable.
Use the same inputs and options with `--check`. External layout audits
do not yet reconstruct GOT use or relaxation decisions.

A fixed-address GOT link can use a linker script. Include a selector
such as `.got : { *(.got) }` for the synthetic table. The same script
can select custom sections from the input objects.

## What moves

The [planner](../verification/LinkPicGot.lean) retains the symbol edge
and the raw relocation code through archive selection and section GC.
It takes the first occurrence of each surviving indirect key. Global
uses across objects share that key. A local key includes the file and
symbol table index. A slot contains the winner's address, or zero for
an unresolved ordinary weak name. The displacement is the slot address
plus the RELA addend minus the address of the field.

* Plain GOTPCREL (9) always uses a slot. GOTPCRELX (41) and
  REX_GOTPCRELX (42) allow relaxation. The recognized instructions
  are RIP-relative indirect calls, jumps and 64-bit MOV loads with
  REX.W or REX.WR. The replacements preserve instruction size and next RIP.
  The code bytes must be literals in an executable contribution and
  the addend must be -4. Other forms keep their slots. A possible
  extra prefix immediately before the recognized instruction also
  disables relaxation. For example, FS and GS affect an indirect
  memory operand but a direct branch ignores the segment base.
* Relaxation defaults on. The last of `--relax` and `--no-relax` wins.
  A failed range check retries the whole placement with relaxation
  disabled. A displacement that still does not fit fails the link.
* In a [static PIE](../verification/LinkPicPie.lean), GOT slots and
  absolute 64-bit fields targeting image definitions need the bias.
  Absolute symbols, command assignments, absent weak values and
  symbol sizes stay fixed. Direct PC fields can only target moving
  definitions. Narrow absolute addresses of moving definitions,
  relative pointers at odd addresses or in read-only loads, and
  alignments above one page are rejected. Static PIE uses the default
  layout. It rejects linker scripts. GOT and PIE links do not yet
  support explicit PHDRS, constant pooling, local-exec TLS, frame compaction,
  `--eh-frame-hdr` or synthetic load boundary symbols.

The linker measures compressed RELR space on the ordinary packed
layout. It adds the startup code, read-only table and writable
dynamic directory, then encodes the final addresses and checks the
size. A single writable run can move as a unit without changing bitmap
distances. The output has no interpreter or dependencies. The
[entry routine](../verification/LinkPicStartup.lean) subtracts a
link-time RIP from the corresponding runtime RIP, walks direct words
and 63-bit windows, then jumps to the requested entry with the
original stack and %rdx.

## Checks and proof boundaries

[Field readback](../verification/LinkPicWriter.lean) covers the ELF
directory, instruction bytes, slots, table and startup code. The
[PIC proofs](../verification/LinkPicProofs.lean) relate live uses to
keys, compare the indirect and direct next-RIP calculations to the
selected value and show how rebasing affects a signed displacement.
[Pic.link_fields](../verification/LinkPicImageProofs.lean) recovers
the selected input job, the actual relaxation mode and the inclusion
of all lowered fields in the successfully written file.
For a successful link with a relative manifest, `Pic.link_loaded`
uses the [independent program-header reader](../verification/RelrElf.lean)
and [relative loader theorem](relr-proof.md) to establish the expected
word values and visit counts for every bias and permutation of actions.
This is a proof about the loader model. The kernel and execution of
the x86 instruction stream are tested separately.

From the repository root run

```sh
python3 verification/link_pic.py "$ref" --bald target/debug/bald-elf
```

The [fixtures](../verification/link_pic.py) run assembly, GCC and, when
available, Clang PIC code, compare static executions with GNU ld and optionally Bald,
and corrupt individual fields to exercise rejection. They execute
the PIE directly and also force four placements, including one below
the link-time base. These tests change only
the kernel-facing ELF type, entry and segment addresses. The pointer
contents, bootstrap, user code and relocation table stay unchanged.
GNU ld and Bald also link the same objects as interpreter-free PIEs.
For these two controls the fixture independently decodes the RELR
sites, checks their symbol-relative values and applies the load bias
before execution. These files rely on a runtime for relocation. The
Lean-linked PIE performs those writes itself.
