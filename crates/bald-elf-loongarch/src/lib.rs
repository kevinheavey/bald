//! LoongArch ELF definitions. Every instruction is four bytes, little-endian,
//! with immediates in a few fixed field shapes named after the psABI's
//! operand encodings (`k12`, `j20`, ...).
//! <https://github.com/loongson/la-abi-specs/blob/release/laelf.adoc>
#![no_std]
#![forbid(unsafe_code)]

// ELF header flags: the base ABI (float-register use) in the low three bits
// and the object-file ABI version above them.
pub const EF_LOONGARCH_ABI_MODIFIER_MASK: u32 = 0x7;
pub const EF_LOONGARCH_OBJABI_V1: u32 = 0x40;
pub const EF_LOONGARCH_OBJABI_MASK: u32 = 0xc0;

/// First and last of the old stack-machine relocations (`R_LARCH_SOP_*`),
/// which binutils stopped emitting in 2.40. Mold does not accept them.
pub const R_LARCH_SOP_PUSH_PCREL: u32 = 22;
pub const R_LARCH_SOP_POP_32_U: u32 = 46;

bald_indexed_names::define_relocations! {
    fn named_relocation;
    pub R_LARCH_NONE = 0,
    pub R_LARCH_32 = 1,
    pub R_LARCH_64 = 2,
    pub R_LARCH_RELATIVE = 3,
    pub R_LARCH_COPY = 4,
    pub R_LARCH_JUMP_SLOT = 5,
    R_LARCH_TLS_DTPMOD32 = 6,
    R_LARCH_TLS_DTPMOD64 = 7,
    pub R_LARCH_TLS_DTPREL32 = 8,
    pub R_LARCH_TLS_DTPREL64 = 9,
    R_LARCH_TLS_TPREL32 = 10,
    R_LARCH_TLS_TPREL64 = 11,
    pub R_LARCH_IRELATIVE = 12,
    R_LARCH_TLS_DESC32 = 13,
    R_LARCH_TLS_DESC64 = 14,
    pub R_LARCH_MARK_LA = 20,
    pub R_LARCH_MARK_PCREL = 21,
    pub R_LARCH_ADD8 = 47,
    pub R_LARCH_ADD16 = 48,
    R_LARCH_ADD24 = 49,
    pub R_LARCH_ADD32 = 50,
    pub R_LARCH_ADD64 = 51,
    pub R_LARCH_SUB8 = 52,
    pub R_LARCH_SUB16 = 53,
    R_LARCH_SUB24 = 54,
    pub R_LARCH_SUB32 = 55,
    pub R_LARCH_SUB64 = 56,
    R_LARCH_GNU_VTINHERIT = 57,
    R_LARCH_GNU_VTENTRY = 58,
    pub R_LARCH_B16 = 64,
    pub R_LARCH_B21 = 65,
    pub R_LARCH_B26 = 66,
    pub R_LARCH_ABS_HI20 = 67,
    pub R_LARCH_ABS_LO12 = 68,
    pub R_LARCH_ABS64_LO20 = 69,
    pub R_LARCH_ABS64_HI12 = 70,
    pub R_LARCH_PCALA_HI20 = 71,
    pub R_LARCH_PCALA_LO12 = 72,
    pub R_LARCH_PCALA64_LO20 = 73,
    pub R_LARCH_PCALA64_HI12 = 74,
    pub R_LARCH_GOT_PC_HI20 = 75,
    pub R_LARCH_GOT_PC_LO12 = 76,
    pub R_LARCH_GOT64_PC_LO20 = 77,
    pub R_LARCH_GOT64_PC_HI12 = 78,
    pub R_LARCH_GOT_HI20 = 79,
    pub R_LARCH_GOT_LO12 = 80,
    pub R_LARCH_GOT64_LO20 = 81,
    pub R_LARCH_GOT64_HI12 = 82,
    pub R_LARCH_TLS_LE_HI20 = 83,
    pub R_LARCH_TLS_LE_LO12 = 84,
    pub R_LARCH_TLS_LE64_LO20 = 85,
    pub R_LARCH_TLS_LE64_HI12 = 86,
    pub R_LARCH_TLS_IE_PC_HI20 = 87,
    pub R_LARCH_TLS_IE_PC_LO12 = 88,
    pub R_LARCH_TLS_IE64_PC_LO20 = 89,
    pub R_LARCH_TLS_IE64_PC_HI12 = 90,
    pub R_LARCH_TLS_IE_HI20 = 91,
    pub R_LARCH_TLS_IE_LO12 = 92,
    pub R_LARCH_TLS_IE64_LO20 = 93,
    pub R_LARCH_TLS_IE64_HI12 = 94,
    pub R_LARCH_TLS_LD_PC_HI20 = 95,
    pub R_LARCH_TLS_LD_HI20 = 96,
    pub R_LARCH_TLS_GD_PC_HI20 = 97,
    pub R_LARCH_TLS_GD_HI20 = 98,
    pub R_LARCH_32_PCREL = 99,
    pub R_LARCH_RELAX = 100,
    R_LARCH_DELETE = 101,
    pub R_LARCH_ALIGN = 102,
    pub R_LARCH_PCREL20_S2 = 103,
    R_LARCH_CFA = 104,
    pub R_LARCH_ADD6 = 105,
    pub R_LARCH_SUB6 = 106,
    pub R_LARCH_ADD_ULEB128 = 107,
    pub R_LARCH_SUB_ULEB128 = 108,
    pub R_LARCH_64_PCREL = 109,
    pub R_LARCH_CALL36 = 110,
    pub R_LARCH_TLS_DESC_PC_HI20 = 111,
    pub R_LARCH_TLS_DESC_PC_LO12 = 112,
    pub R_LARCH_TLS_DESC64_PC_LO20 = 113,
    pub R_LARCH_TLS_DESC64_PC_HI12 = 114,
    R_LARCH_TLS_DESC_HI20 = 115,
    R_LARCH_TLS_DESC_LO12 = 116,
    R_LARCH_TLS_DESC64_LO20 = 117,
    R_LARCH_TLS_DESC64_HI12 = 118,
    pub R_LARCH_TLS_DESC_LD = 119,
    pub R_LARCH_TLS_DESC_CALL = 120,
    pub R_LARCH_TLS_LE_HI20_R = 121,
    pub R_LARCH_TLS_LE_ADD_R = 122,
    pub R_LARCH_TLS_LE_LO12_R = 123,
    pub R_LARCH_TLS_LD_PCREL20_S2 = 124,
    pub R_LARCH_TLS_GD_PCREL20_S2 = 125,
    pub R_LARCH_TLS_DESC_PCREL20_S2 = 126,

    pub R_LARCH_CALL30 = 127,
    pub R_LARCH_PCADD_HI20 = 128,
    pub R_LARCH_PCADD_LO12 = 129,
    pub R_LARCH_GOT_PCADD_HI20 = 130,
    pub R_LARCH_GOT_PCADD_LO12 = 131,
    pub R_LARCH_TLS_IE_PCADD_HI20 = 132,
    pub R_LARCH_TLS_IE_PCADD_LO12 = 133,
    pub R_LARCH_TLS_LD_PCADD_HI20 = 134,
    pub R_LARCH_TLS_LD_PCADD_LO12 = 135,
    pub R_LARCH_TLS_GD_PCADD_HI20 = 136,
    pub R_LARCH_TLS_GD_PCADD_LO12 = 137,
    pub R_LARCH_TLS_DESC_PCADD_HI20 = 138,
    pub R_LARCH_TLS_DESC_PCADD_LO12 = 139,
}

// The dynamic relocations whose number depends on the ELF class.
pub const fn r_word(elf32: bool) -> u32 {
    if elf32 { R_LARCH_32 } else { R_LARCH_64 }
}
pub const fn r_tpoff(elf32: bool) -> u32 {
    if elf32 { R_LARCH_TLS_TPREL32 } else { R_LARCH_TLS_TPREL64 }
}
pub const fn r_tlsdesc(elf32: bool) -> u32 {
    if elf32 { R_LARCH_TLS_DESC32 } else { R_LARCH_TLS_DESC64 }
}
pub const fn r_dtpmod(elf32: bool) -> u32 {
    if elf32 { R_LARCH_TLS_DTPMOD32 } else { R_LARCH_TLS_DTPMOD64 }
}
pub const fn r_dtpoff(elf32: bool) -> u32 {
    if elf32 { R_LARCH_TLS_DTPREL32 } else { R_LARCH_TLS_DTPREL64 }
}

/// A LoongArch relocation's psABI name, for diagnostics.
pub fn rtype_name(rtype: u32) -> &'static str {
    match rtype {
        R_LARCH_SOP_PUSH_PCREL..=R_LARCH_SOP_POP_32_U => "R_LARCH_SOP_* (stack-based)",
        _ => named_relocation(rtype).unwrap_or("an unknown LoongArch relocation"),
    }
}

/// Merge the inputs' header flags the way GNU ld does: every object must use
/// the same base ABI (soft, single or double float — mixing them passes
/// floating-point arguments in different registers), and the output claims
/// the newest object-file ABI version any input uses. An input with no base
/// ABI recorded (a data-only object from some tools) constrains nothing.
pub fn merge_eflags(flags: impl IntoIterator<Item = u32>) -> Result<u32, &'static str> {
    let mut abi = 0;
    let mut objabi = 0;
    for f in flags {
        let this = f & EF_LOONGARCH_ABI_MODIFIER_MASK;
        if this != 0 {
            if abi != 0 && abi != this {
                return Err("cannot link LoongArch objects with different floating-point ABIs");
            }
            abi = this;
        }
        if f & !(EF_LOONGARCH_ABI_MODIFIER_MASK | EF_LOONGARCH_OBJABI_MASK) != 0 {
            return Err("unknown LoongArch ELF header flags");
        }
        objabi = objabi.max(f & EF_LOONGARCH_OBJABI_MASK);
    }
    if objabi > EF_LOONGARCH_OBJABI_V1 {
        return Err("unsupported LoongArch object-file ABI version");
    }
    Ok(abi | objabi)
}

/// The 4 KiB page an address lies in: what `pcalau12i` materializes.
#[inline(always)]
const fn page(value: u64) -> u64 {
    value & !0xfff
}

/// `%pc_hi20`: the page delta a `pcalau12i` at `pc` must add so that a
/// sign-extended low 12 bits added afterwards lands on `value`. Unlike RISC-V's
/// `auipc`, `pcalau12i` clears bits 11:0, so the carry is taken on the target
/// page rather than on the displacement.
#[inline(always)]
pub const fn hi20(value: u64, pc: u64) -> u32 {
    ((page(value.wrapping_add(0x800)).wrapping_sub(page(pc)) >> 12) & 0xf_ffff) as u32
}

/// The full 64-bit page delta the large-code-model sequence
/// (`pcalau12i`, `addi.d`, `lu32i.d`, `lu52i.d`) builds, per the psABI.
/// `pc` is the address of that sequence's `pcalau12i`, compensating the
/// sign extensions of the low 12 and 32 bits.
#[inline(always)]
const fn higher(value: u64, pc: u64) -> u64 {
    let adjust = if value & 0x800 != 0 { 0x1000u64.wrapping_sub(0x1_0000_0000) } else { 0 };
    page(value.wrapping_add(0x8000_0000).wrapping_add(adjust)).wrapping_sub(page(pc))
}

/// Bits 51:32 of `higher`, for `lu32i.d`.
#[inline(always)]
pub const fn higher20(value: u64, pc: u64) -> u32 {
    ((higher(value, pc) >> 32) & 0xf_ffff) as u32
}

/// Bits 63:52 of `higher`, for `lu52i.d`.
#[inline(always)]
pub const fn highest12(value: u64, pc: u64) -> u32 {
    (higher(value, pc) >> 52) as u32
}

/// Destination register (bits 4:0).
#[inline(always)]
pub const fn rd(insn: u32) -> u32 {
    insn & 0x1f
}

/// First source register (bits 9:5).
#[inline(always)]
pub const fn rj(insn: u32) -> u32 {
    (insn >> 5) & 0x1f
}

/// Use the thread pointer (`$r2`) as the first source register.
#[inline(always)]
pub const fn with_tp_source(insn: u32) -> u32 {
    (insn & !(0x1f << 5)) | (2 << 5)
}

/// 12-bit immediate in bits 21:10 (`addi`, `ld`, `ori`, `lu52i.d`).
#[inline(always)]
pub const fn k12(insn: u32, value: u64) -> u32 {
    (insn & 0xffc0_03ff) | (((value & 0xfff) as u32) << 10)
}

/// 16-bit immediate in bits 25:10 (`jirl`, `beq` family).
#[inline(always)]
pub const fn k16(insn: u32, value: u64) -> u32 {
    (insn & 0xfc00_03ff) | (((value & 0xffff) as u32) << 10)
}

/// 20-bit immediate in bits 24:5 (`lu12i.w`, `lu32i.d`, `pcalau12i`,
/// `pcaddi`, `pcaddu18i`).
#[inline(always)]
pub const fn j20(insn: u32, value: u64) -> u32 {
    (insn & 0xfe00_001f) | (((value & 0xf_ffff) as u32) << 5)
}

/// 21-bit offset split as bits 15:0 in 25:10 and 20:16 in 4:0 (`beqz`,
/// `bnez`).
#[inline(always)]
pub const fn d5k16(insn: u32, value: u64) -> u32 {
    (insn & 0xfc00_03e0) | (((value & 0xffff) as u32) << 10) | (((value >> 16) & 0x1f) as u32)
}

/// 26-bit offset split as bits 15:0 in 25:10 and 25:16 in 9:0 (`b`, `bl`).
#[inline(always)]
pub const fn d10k16(insn: u32, value: u64) -> u32 {
    (insn & 0xfc00_0000) | (((value & 0xffff) as u32) << 10) | (((value >> 16) & 0x3ff) as u32)
}

pub const NOP: u32 = 0x0340_0000; // andi $zero, $zero, 0
pub const BREAK: u32 = 0x002a_0000;
/// `pcaddi rd, 0`: rd = pc + (si20 << 2).
pub const PCADDI: u32 = 0x1800_0000;
/// `addi.d rd, rj, 0`.
pub const ADDI_D: u32 = 0x02c0_0000;
/// `b` and `bl` with a zero offset.
pub const B: u32 = 0x5000_0000;
pub const BL: u32 = 0x5400_0000;

#[inline(always)]
pub const fn is_addi_d(insn: u32) -> bool {
    insn & 0xffc0_0000 == ADDI_D
}

#[inline(always)]
pub const fn is_ld_d(insn: u32) -> bool {
    insn & 0xffc0_0000 == 0x28c0_0000
}

#[inline(always)]
pub const fn is_jirl(insn: u32) -> bool {
    insn & 0xfc00_0000 == 0x4c00_0000
}

/// PLT0, the lazy-binding trampoline. An entry's `jirl` leaves its own
/// address + 12 in $t1 and the lazy slot's contents — this very PLT0 — in
/// $t3, so the difference identifies the entry; the resolver wants it as an
/// index scaled by the word size, with $t0 holding the link map.
const PLT0: [u32; 8] = [
    0x1a00_000e, // pcalau12i $t2, %pc_hi20(.got.plt)
    0x0011_bdad, // sub.d     $t1, $t1, $t3
    0x28c0_01cf, // ld.d      $t3, $t2, %lo12(.got.plt)   # _dl_runtime_resolve
    0x02ff_51ad, // addi.d    $t1, $t1, -44               # .plt entry
    0x02c0_01cc, // addi.d    $t0, $t2, %lo12(.got.plt)   # &.got.plt
    0x0045_05ad, // srli.d    $t1, $t1, 1                 # .plt entry offset
    0x28c0_218c, // ld.d      $t0, $t0, 8                 # link map
    0x4c00_01e0, // jr        $t3
];

/// LA32's PLT0: word-sized loads, and the offset scaled down by 4.
const PLT0_32: [u32; 8] = [
    0x1a00_000e, // pcalau12i $t2, %pc_hi20(.got.plt)
    0x0011_3dad, // sub.w     $t1, $t1, $t3
    0x2880_01cf, // ld.w      $t3, $t2, %lo12(.got.plt)   # _dl_runtime_resolve
    0x02bf_51ad, // addi.w    $t1, $t1, -44               # .plt entry
    0x0280_01cc, // addi.w    $t0, $t2, %lo12(.got.plt)   # &.got.plt
    0x0044_89ad, // srli.w    $t1, $t1, 2                 # .plt entry offset
    0x2880_118c, // ld.w      $t0, $t0, 4                 # link map
    0x4c00_01e0, // jr        $t3
];

/// A PLT (or IPLT) entry: load the slot and jump, leaving the return address
/// PLT0 reads in $t1.
const PLT_ENTRY: [u32; 4] = [
    0x1a00_000f, // pcalau12i $t3, %pc_hi20(slot)
    0x28c0_01ef, // ld.d      $t3, $t3, %lo12(slot)
    0x4c00_01ed, // jirl      $t1, $t3, 0
    BREAK,
];

/// `ld.w $t3, $t3, %lo12(slot)`, LA32's entry load.
const PLT_ENTRY_LD_W: u32 = 0x2880_01ef;

/// The words of a PLT entry at `pc` that loads `slot`.
pub const fn plt_entry(slot: u64, pc: u64, la32: bool) -> [u32; 4] {
    let ld = if la32 { PLT_ENTRY_LD_W } else { PLT_ENTRY[1] };
    [j20(PLT_ENTRY[0], hi20(slot, pc) as u64), k12(ld, slot), PLT_ENTRY[2], PLT_ENTRY[3]]
}

/// PLT0 at `pc` for a `.got.plt` at `got_plt`.
pub const fn plt0(got_plt: u64, pc: u64, la32: bool) -> [u32; 8] {
    let mut words = if la32 { PLT0_32 } else { PLT0 };
    words[0] = j20(words[0], hi20(got_plt, pc) as u64);
    words[2] = k12(words[2], got_plt);
    words[4] = k12(words[4], got_plt);
    words
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pc_relative_pairs_rebuild_the_target() {
        // pcalau12i + addi.d reach ±2 GiB:
        // page(pc) + (hi20 << 12) + sext(lo12) == value.
        for pc in [0x1_2000_0000u64, 0x1_2000_0ffc, 0x7fff_f000] {
            for value in
                [pc, pc + 0x7ff, pc + 0x800, pc - 0x801, page(pc) + 0x7fff_f7ff, page(pc).wrapping_sub(0x8000_0000)]
            {
                let hi = hi20(value, pc) as u64;
                let hi = ((hi << 44) as i64 >> 32) as u64;
                let lo = ((value << 52) as i64 >> 52) as u64;
                assert_eq!(page(pc).wrapping_add(hi).wrapping_add(lo), value);
            }
        }
    }

    #[test]
    fn large_model_sequence_rebuilds_any_target() {
        for pc in [0x1_2000_0000u64, 0x1_2345_6ffc] {
            for value in [0u64, 0x800, 0xffff_ffff_ffff_f800, 0x1234_5678_9abc_def0, pc + 8] {
                // pcalau12i t0; addi.d t1, zero, lo12; lu32i.d t1, lo20;
                // lu52i.d t1, t1, hi12; add.d t0, t0, t1.
                let hi = ((u64::from(hi20(value, pc)) << 44) as i64 >> 32) as u64;
                let t0 = page(pc).wrapping_add(hi);
                let mut t1 = ((value << 52) as i64 >> 52) as u64;
                t1 = (t1 & 0xffff_ffff) | ((u64::from(higher20(value, pc)) << 44) as i64 >> 12) as u64;
                t1 = (t1 & 0x000f_ffff_ffff_ffff) | (u64::from(highest12(value, pc)) << 52);
                assert_eq!(t0.wrapping_add(t1), value, "pc={pc:#x} value={value:#x}");
            }
        }
    }

    #[test]
    fn field_writers_touch_only_their_bits() {
        assert_eq!(k12(0xffff_ffff, 0), 0xffc0_03ff);
        assert_eq!(k16(0xffff_ffff, 0), 0xfc00_03ff);
        assert_eq!(j20(0xffff_ffff, 0), 0xfe00_001f);
        assert_eq!(d5k16(0xffff_ffff, 0), 0xfc00_03e0);
        assert_eq!(d10k16(0xffff_ffff, 0), 0xfc00_0000);
        assert_eq!(d10k16(BL, u64::MAX), 0x57ff_ffff);
    }

    #[test]
    fn header_flags_merge_by_abi() {
        assert_eq!(merge_eflags([0x43, 0x43]), Ok(0x43));
        assert_eq!(merge_eflags([0x03, 0x43]), Ok(0x43));
        assert_eq!(merge_eflags([0, 0x43]), Ok(0x43));
        assert!(merge_eflags([0x43, 0x41]).is_err());
    }
}

#[cfg(kani)]
mod proofs;
