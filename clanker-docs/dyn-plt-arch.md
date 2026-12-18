# Decoding PLT entries on 20 targets

[DynPltArch.lean](../verification/DynPltArch.lean) proves effective
address equations for i386 and all 19 non-x86 Bald targets. For example,
`riscv` states that for **any** PC and slot in the representable range,
decoding the actual high and low fields in the projected AUIPC and
load instructions recovers that slot. The proof covers both XLENs,
including the carry when the low 12 bits represent a negative offset.
The admitted displacement is from −2,147,485,696 to 2,147,481,599 bytes.
The choice of signed 12-bit low field shifts the interval by 2,048.

## Statements

| Target family | Scope of the equations |
| --- | --- |
| RISC-V 32/64 LE and BE | `riscv` decodes AUIPC and LW/LD from the entry PC. |
| LoongArch 32/64 | `loong` decodes PCALAU12I and LD.W/D from the PC page. The carry uses the slot's low bits. |
| RISC-V and LoongArch | `lazyIndex` recovers the byte index passed to the resolver from the return PC for any entry number. |
| AArch64 LE/BE | `aarch64` recombines both ADRP fields and checks that scaled LDR and unscaled ADD address the same aligned slot. The PC is the ADRP address after any landing pad. |
| ARM LE/BE8 | `armShort` proves the ordinary 8+8+12 split and `armLong` proves the 4+8+8+12 form, accounting for the Thumb prefix and ARM pipeline. `armFallback` covers every successful far split with rotated immediates, ADD/SUB and a signed load displacement. |
| PowerPC32 | `power32` checks both signed halves of the address relative to the saved PC, modulo 32 bits. |
| PowerPC64 ELFv1 BE and ELFv2 LE/BE | `power64` proves the TOC displacement for descriptor and direct slots. `powerTail` checks the branch to the shared tail. `power10` covers the prefixed PC-relative load. |
| SPARC V9 | `sparc` checks the entry index and branch to PLT1. `sparcLarge` checks the data-word address relative to the saved call PC. |
| SH-4 LE/BE | `sh4` checks PIC and absolute literals and the relocation byte offset. |
| s390x and m68k | `s390` decodes the halfword-scaled LARL displacement. `m68k` checks the extension-word-relative indirect jump. |
| i386 | `i386` checks absolute and EBX-relative operands, REL byte offset and jump back to PLT0 for classic, merged IBT and split IBT. `i386Retpoline` checks the three relative edges of the retpoline entry. |

The results require the alignment and immediate ranges shown in each
statement. They concern the address used for a load or branch. The
contents eventually installed at JUMP_SLOT have separate mixed-group
and live tests. These proofs do not establish a full instruction-set
semantics, register preservation or execution of the resolver. The
ARM fallback theorem proves soundness of any successful split. It
does not claim that a short form exists for every distant slot.

## Production connection

[The integer formulas](../verification/DynPltArchRust.lean) are shared by
the decoding proofs, Aeneas checks and native replay. The functional
proofs use Rust lowered by Charon and translated by Aeneas.

* [RISC-V](../verification/aeneas/DynPltRiscv.lean) covers both patchers
  when the signed high-field addition fits.
  [LoongArch](../verification/aeneas/DynPltLoong.lean) covers all four
  words and wrapping page arithmetic.
* [ARM](../verification/aeneas/DynPltArm.lean) checks the AArch64 ADRP,
  LDR and ADD closures for addresses below 2^63, and the ARM32 rotated
  immediate encoder for a shifted byte. The surrounding far-branch
  search remains a control and replay check.
* [PowerPC and i386](../verification/aeneas/DynPltPower.lean) covers
  adjusted halves, the branch to the tail and the lazy retpoline slot.
  [SPARC](../verification/aeneas/DynPltSparc.lean) covers both entry
  forms when the saved PC fits. [s390x](../verification/aeneas/DynPltS390.lean)
  covers the signed halfword displacement.

The [control manifest](../verification/aeneas/control/plt-arch.txt)
selects the writers, templates and helpers. Lean checks their typed
operands, branches and selected arithmetic paths against the shared
formulas. These checks use supplied inputs, helper contracts and
representative addresses, including negative displacements and carries.
They do not prove the entire output loop or memory writes.

Two comparisons check the projection against concrete production code.

* [The Rust probe](../verification/dyn_plt_arch_probe.rs) calls the
  actual writers on three different symbol indices at each of six
  address layouts. It reads the generated relocation site and checks
  symbol number and opcode for the 360 regular entries. Ten more cases force the ARM fallback
  search in both byte orders. Lean compares the
  emitted instruction fields with the projection at those sites. Cases
  include negative displacements, low-field carries, AArch64 BTI/PAC
  envelopes, SH PIC literals and merged i386 IBT pads.
* [The file replay](../verification/DynPltArchReplay.lean) uses the
  versioned [mixed fixtures](../verification/dyn_parity.py). GNU
  readelf locates code and GOT sections. Lean reads the executable
  bytes, validates the dynamic tables and the versioned `choose`
  JUMP_SLOT, then checks actual instruction words and effective
  addresses. This covers 24 linked files including both ARM long
  variants and split IBT and retpoline i386 executables. One changed
  instruction or displacement in each file must fail. Separate Aeneas
  checks alter 17 instruction fields, templates or operands and also
  reverse selected branches.

## Run

Run the [fork check](aeneas.md) from the repository root. The separate
native replay needs GNU readelf, the Cargo build environment and
`DynPltArch` and `DynParityProof` compiled on LEAN_PATH.

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_plt_arch_native.py --linker target/debug/bald-elf
```
