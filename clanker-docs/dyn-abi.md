# Ordinary dynamic words across ELF targets

[Portable groups](dyn-portable.md) extend the single-object checks to
versioned dependency graphs. [Special PLT writes](dyn-special.md) cover
PowerPC64 ELFv1 descriptors and SPARC64 instructions.

[DynAbi.lean](../verification/DynAbi.lean) classifies dynamic relocation
numbers and executes ordinary data-word writes. The model takes the
target machine, class, byte order and flags from the ELF header.
It uses the dynamic [symbol resolver](dyn-resolve.md) for symbolic
relocations and supports either weak symbol policy. Scope construction
is a separate step.

## Coverage

The table gives production relocation numbers for the 21 variants of
`bald_elf_types::Arch`. Width is in bytes. Each LE/BE entry covers both
byte orders.

| Target | Width | Order | Format | Relative | Absolute | GOT | PLT |
| --- | ---: | --- | --- | ---: | ---: | ---: | ---: |
| x86-64 | 8 | LE | RELA | 8 | 1 | 6 | 7 |
| i386 | 4 | LE | REL | 8 | 1 | 6 | 7 |
| AArch64 | 8 | LE/BE | RELA | 1027 | 257 | 1025 | 1026 |
| ARM | 4 | LE/BE | REL | 23 | 2 | 21 | 22 |
| RISC-V 64 | 8 | LE/BE | RELA | 3 | 2 | 2 | 5 |
| RISC-V 32 | 4 | LE/BE | RELA | 3 | 1 | 1 | 5 |
| LoongArch 64 | 8 | LE | RELA | 3 | 2 | 2 | 5 |
| LoongArch 32 | 4 | LE | RELA | 3 | 1 | 1 | 5 |
| SuperH SH-4 | 4 | LE/BE | RELA | 165 | 1 | 163 | 164 |
| s390x | 8 | BE | RELA | 12 | 22 | 10 | 11 |
| PowerPC64 ELFv2 | 8 | LE/BE | RELA | 22 | 38 | 20 | 21 |
| PowerPC64 ELFv1 | 8 | BE | RELA | 22 | 38 | 20 | refused |
| PowerPC32 secure PLT | 4 | BE | RELA | 22 | 1 | 20 | 21 |
| SPARC V9 | 8 | BE | RELA | 22 | 32 | 20 | refused |
| m68k | 4 | BE | RELA | 22 | 1 | 20 | 21 |

PowerPC64 ELFv1 and SPARC V9 use relocation 21 for special PLT updates.
A function descriptor or instruction sequence needs its own semantics.
ARM and AArch64 byte order here always refers to data.

## Lean guarantees

* `Relr.Dynamic.Abi.classify_iff` gives the exact conditions for every
  accepted relocation class. RISC-V and LoongArch share an absolute
  opcode with imported GOT entries. The classifier preserves the
  absolute addend in this case.
* `word_exact` proves the unique classification, the ABI equation on
  reading back the actual bytes and preservation of all bytes outside
  the word. Relative words receive B+A and absolute words receive S+A
  modulo the target width. B denotes the load bias and S the address
  selected by the resolver. REL uses the mapped initial value for A.
  RELA uses the record, with an in-place fallback for a zero addend
  on SH-4 RELATIVE. Separate GOT and PLT opcodes write S and the model
  accepts only zero addends for these RELA forms.
* `table_exact` proves the equations for every row of any successful
  pairwise disjoint schedule, with the implicit addends taken from the
  original mapped bytes. All bytes outside the union of writes survive.
  The theorem has no bound on the number of relocations.

## Reproduction and boundary

Run `python3 verification/dyn_abi.py --linker target/debug/bald-elf`
with the dynamic Lean modules on LEAN_PATH. The [Rust probe](../verification/dyn_abi_probe.rs)
uses the linked crates to report all four codes and the wire format for
each architecture. The generator builds a relocatable object per variant,
including the local and global symbol tables, and links each as a DSO
with Bald. SH-4 input addends reside in the data even though its object
uses RELA records. ARM BE uses BE8 and PowerPC64 ELFv1 uses GNU flavor.

[Replay](../verification/DynAbiReplay.lean) reads the headers, load
segments, dynamic directory, named symbols, relocation records and data
in target byte order. All 21 files contain a relative reference to
the local word plus three, an imported address minus seven and a
sentinel. The checks vary the scope address and bias across three
pairs including zero and the maximum word, apply both orders, and
require failure for an absent strong import. Separate synthetic GOT
and PLT rows exercise the slot classes and their refusal paths.

These are data DSOs. The replay supplies the ordinary export and
tests the target-specific bytes without running foreign instructions.
The proof assumes a decoded row with the correct symbol reference and
an already constructed scope. The matrix does not establish dependency
discovery on every machine, instruction or descriptor rewrites, TLS,
IFUNC, copy relocations, lazy binding or the behavior of an OS loader.
