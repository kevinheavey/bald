# Static x86-64 GOT links in Lean

The [reference linker](link-reference.md) detects GOTPCREL inputs,
including archive members. It uses the [PIC front end](../verification/LinkPic.lean)
for these links. The ordinary static and incremental
readers still reject relocation codes they cannot lower.

## Try a GOT link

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
"$ref" -o program --no-relax start.o
"$ref" --check program --no-relax start.o
readelf -x .got program
./program
echo "$?"  # 42
```

Both loads use one eight-byte slot. Omit `--no-relax` to let the linker
turn eligible loads into LEAs. Use the same inputs and options with `--check`. External layout audits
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
* These links do not yet support the separate runtime profile,
  synthesized load boundary symbols, explicit PHDRS or constant pooling.

## Checks and proof boundaries

[Field readback](../verification/LinkPicWriter.lean) covers the ELF
directory, instruction bytes, and GOT slots. The
[PIC proofs](../verification/LinkPicProofs.lean) relate live uses to
keys, compare the indirect and direct next-RIP calculations to the
selected value and show how rebasing affects a signed displacement.

From the repository root run

```sh
python3 verification/link_pic.py "$ref" --bald target/debug/bald-elf
```

The [fixtures](../verification/link_pic.py) run assembly, GCC and, when
available, Clang PIC code, compare static executions with GNU ld and optionally Bald,
and corrupt individual fields to exercise rejection.
