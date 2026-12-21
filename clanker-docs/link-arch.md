# Static instruction relocations in the Lean linker

[LinkReferenceMain](../verification/LinkReferenceMain.lean) selects the
backend from the first object's ELF machine, including the first
member of an archive. It accepts little-endian ELF64 objects and GNU
regular and thin archives. The output uses the [static
linker's](link-reference.md) packed layout with 4 KiB
pages. Use `-o` for a new file and `--check` to validate its directory and
live fields against the inputs. Alternate-layout audits and unwind sections are outside this profile.

## Run the checks

Follow the [build instructions](link-reference.md#run-it) for the reference
and Bald. From the repository root, run

```sh
python3 verification/link_arch.py "$LEAN_PATH/LinkReferenceMain" --bald target/debug/bald-elf
```

Clang's integrated assembler supplies the objects. Set `CLANG` to a
cross-capable Clang if needed. The tests decode instruction words from
the actual loads and damage individual fields. With `qemu-aarch64` on
PATH they also execute the results, including Bald and LLD when supplied
or installed. Each linker chooses its own layout.

## Shared construction

[Arch](../verification/LinkReferenceArch.lean) uses the ELF reader with
an explicit machine, the same section and symbol checks as the x86-64
reference, and the shared winner selection, COMMON allocation and GC.
[Archive search](../verification/LinkReferenceArchArchive.lean) uses
the same index and member checks, ordered groups, whole-archive mode
and extraction policies. Even a lazy member must match the selected
machine. The [selection proof](../verification/LinkReferenceArchArchiveProofs.lean)
relates each successful search to the exact sequence of extracted bytes
used by the backend. For each RELA row it retains the original instruction, operand and signed
addend. A dependency edge keeps the target live before placement. Only
bytes outside the relocation spans become literals. The backend computes
the instruction fields at final addresses. The common writer checks
bounds and disjointness, then emits the directory, literals and fields.

[The proofs](../verification/LinkReferenceArchProofs.lean) show that a
successful construction passes the checker, preserves the ELF machine
and flags, and writes each live 32-bit instruction word that fits.
The instruction lemmas apply to the encoded operands. They do not prove
the selection of each encoding from arbitrary raw input or model CPU
execution.

## AArch64

[The backend](../verification/LinkReferenceAArch64.lean) handles CALL26,
JUMP26, ADR_PREL_PG_HI21, ADD_ABS_LO12_NC, unsigned-offset integer
LDST8/16/32/64_ABS_LO12_NC, ABS64 and PREL32. It checks opcodes, alignment
and signed ranges. ADRP uses the page of the symbol **after** adding the
addend. The proofs recover the signed branch displacement, page delta,
destination register and scaled low offset.

An out-of-range BL or B gets an eight-byte-aligned veneer at the end of
its caller's contribution. The veneer loads the absolute target into x16
and branches through it, preserving LR. Placement repeats when growth
puts another branch out of range. A caller unable to reach its own
veneer fails. Unresolved weak branches and same-section veneers to
non-function symbols are unsupported. The forward and backward tests
request 256 MiB alignment on a code contribution to force veneers
without creating large files.

## RISC-V

[The RV64I backend](../verification/LinkReferenceRiscV.lean) takes
zero-flag ELF64 inputs, for example Clang assembly built with
`--target=riscv64-linux-gnu -march=rv64i -mabi=lp64`. It supports
R_RISCV_64, JAL, CALL and CALL_PLT. A RELAX hint must immediately follow
its call or JAL at the same offset with zero symbol and addend. A JAL
already occupies one instruction. Calls without a hint keep AUIPC/JALR.

For eligible pairs the linker first tries JAL with the original JALR
destination register, including x0 for tail calls. Each pass computes
the shortened section sizes, symbol offsets and sizes, literal and
relocation offsets and final placement from the original coordinates.
It restores every pair whose target no longer fits, then checks the
remaining calls again. Restoration is monotone. The result can keep a
long pair even if a subsequent change would allow shortening it.

A symbol boundary inside a pair prevents its deletion. Nonzero addends
targeting a contribution conservatively disable shortening in that
contribution. Compressed code, other ABI flags and ALIGN relocations
are outside this profile. [The proofs](../verification/LinkReferenceRiscVProofs.lean)
recover the displacement of JAL and AUIPC/JALR and relate the shifted
return label to the shortened call. With `qemu-riscv64` on PATH the
tests also run direct, relaxed, unrelaxed, mixed, distant and tail calls.

The compiler fixture links a freestanding C caller and callee with a
small assembly entry point on both architectures. An AArch64 script
also puts writable data before code to exercise a negative ADRP page
delta and nonzero low offsets.
