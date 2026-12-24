//! RISC-V instruction fields shared by relocation and PLT writers, and the
//! relocation pairing relaxation and application agree on.
//! Callers own displacement arithmetic and range validation.
#![no_std]
#![forbid(unsafe_code)]

use bald_elf_types::{R_RISCV_GOT_HI20, R_RISCV_PCREL_HI20, R_RISCV_TLS_GD_HI20, R_RISCV_TLS_GOT_HI20};

/// Set a U-type immediate, including the carry for a signed low 12-bit part.
#[inline(always)]
pub const fn patch_hi20(instruction: u32, value: i64) -> u32 {
    let hi = ((value + 0x800) >> 12) as u32 & 0xf_ffff;
    (instruction & 0xfff) | (hi << 12)
}

/// Set the low 12 bits of `value` in an I-type instruction.
#[inline(always)]
pub const fn patch_lo12_i(instruction: u32, value: i64) -> u32 {
    (instruction & 0x000f_ffff) | ((value as u32 & 0xfff) << 20)
}

/// Whether `rtype` is the high part of a PC-relative pair: an `auipc`
/// whose label a `PCREL_LO12` relocation names to find it.
#[inline]
pub const fn is_pcrel_hi20(rtype: u32) -> bool {
    matches!(rtype, R_RISCV_PCREL_HI20 | R_RISCV_GOT_HI20 | R_RISCV_TLS_GOT_HI20 | R_RISCV_TLS_GD_HI20)
}

/// Whether a relocation's symbol is not its target but the label of the
/// `auipc` it completes, where a record for that high part has to be.
pub const fn names_high_part(rtype: u32) -> bool {
    matches!(
        rtype,
        bald_elf_types::R_RISCV_PCREL_LO12_I
            | bald_elf_types::R_RISCV_PCREL_LO12_S
            | bald_elf_types::R_RISCV_TLSDESC_LOAD_LO12
            | bald_elf_types::R_RISCV_TLSDESC_ADD_LO12
            | bald_elf_types::R_RISCV_TLSDESC_CALL
    )
}

/// What decides whether a `R_RISCV_PCREL_HI20` pair is written as `lui`/`%lo`.
#[derive(Clone, Copy)]
pub struct AbsolutePairs {
    pub rv64: bool,
    pub pic: bool,
    pub lld: bool,
}

impl AbsolutePairs {
    /// Whether the `auipc` at `place` becomes the `lui` of `target`, which
    /// has `addend` in it. An undefined weak's 0 does not move with a PIC
    /// image. Elsewhere GNU ld reaches any low address so; LLD refuses, but
    /// 0 is surely right.
    pub fn takes(self, target: i64, addend: i64, place: i64, undefined_weak: impl FnOnce() -> bool) -> bool {
        let far = !self.pic
            && self.rv64
            && i32::try_from(target.wrapping_sub(place).wrapping_add(0x800)).is_err()
            && i32::try_from(target.wrapping_add(0x800)).is_ok();
        far && !self.lld || (far || self.pic && target == addend) && undefined_weak()
    }
}

/// Alignment requested by a whole, in-section R_RISCV_ALIGN NOP run.
/// Deletion offsets and lengths use u32; bound the original end before
/// rounding the padding up, so negative addends cannot wrap the alignment.
#[inline]
pub fn padding_alignment(addend: i64, offset: u64, size: u64) -> Option<u64> {
    let padding = addend as u64;
    let limit = size.min(u32::MAX as u64);
    let end = offset.wrapping_add(padding);
    if end > limit || end < offset || (offset | padding) & 1 != 0 {
        return None;
    }
    Some((padding + 1).next_power_of_two())
}

/// CB-type compressed branch (c.beqz/c.bnez): 9-bit signed, even.
pub fn set_rvc_branch(insn: u32, v: i64) -> u32 {
    let i = v as u32;
    let b8 = (i >> 8) & 1;
    let b7_6 = (i >> 6) & 3;
    let b5 = (i >> 5) & 1;
    let b4_3 = (i >> 3) & 3;
    let b2_1 = (i >> 1) & 3;
    let imm_hi = (b8 << 2) | b4_3; // bits 12:10
    let imm_lo = (b7_6 << 3) | (b2_1 << 1) | b5; // bits 6:2
    (insn & 0xe383) | (imm_hi << 10) | (imm_lo << 2)
}
/// CJ-type compressed jump (c.j): 12-bit signed, even.
pub fn set_rvc_jump(insn: u32, v: i64) -> u32 {
    let i = v as u32;
    let b11 = (i >> 11) & 1;
    let b10 = (i >> 10) & 1;
    let b9_8 = (i >> 8) & 3;
    let b7 = (i >> 7) & 1;
    let b6 = (i >> 6) & 1;
    let b5 = (i >> 5) & 1;
    let b4 = (i >> 4) & 1;
    let b3_1 = (i >> 1) & 7;
    let field = (b11 << 10) | (b4 << 9) | (b9_8 << 7) | (b10 << 6) | (b6 << 5) | (b7 << 4) | (b3_1 << 1) | b5;
    (insn & 0xe003) | (field << 2)
}

/// Relocations belonging to absolute or thread-pointer address sequences.
#[inline]
pub fn absolute_or_tls(kind: u32) -> bool {
    matches!(
        kind,
        bald_elf_types::R_RISCV_HI20
            | bald_elf_types::R_RISCV_LO12_I
            | bald_elf_types::R_RISCV_LO12_S
            | bald_elf_types::R_RISCV_TPREL_HI20
            | bald_elf_types::R_RISCV_TPREL_ADD
            | bald_elf_types::R_RISCV_TPREL_LO12_I
            | bald_elf_types::R_RISCV_TPREL_LO12_S
    )
}

/// A signed displacement in [-2^bits, 2^bits), with its low bit implicit.
/// Biasing the signed interval lets one mask check both overflow and alignment.
#[inline(always)]
pub fn fits_branch(value: i64, bits: u32) -> bool {
    (value.wrapping_add(1 << bits) as u64) & !((1u64 << (bits + 1)) - 2) == 0
}

/// B-type conditional branch: 13-bit signed, even, split across the word.
pub fn set_branch(insn: u32, v: i64) -> u32 {
    let i = v as u32;
    let b12 = (i >> 12) & 1;
    let b11 = (i >> 11) & 1;
    let b10_5 = (i >> 5) & 0x3f;
    let b4_1 = (i >> 1) & 0xf;
    (insn & 0x01ff_f07f) | (b12 << 31) | (b10_5 << 25) | (b4_1 << 8) | (b11 << 7)
}
/// J-type jump (jal): 21-bit signed, even.
pub fn set_jal(insn: u32, v: i64) -> u32 {
    let i = v as u32;
    let b20 = (i >> 20) & 1;
    let b19_12 = (i >> 12) & 0xff;
    let b11 = (i >> 11) & 1;
    let b10_1 = (i >> 1) & 0x3ff;
    (insn & 0x0000_0fff) | (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12)
}

/// Put the 12-bit low part of `v` into an S-type instruction (store).
#[inline(always)]
pub const fn patch_lo12_s(insn: u32, v: i64) -> u32 {
    let lo = (v as u32) & 0xfff;
    let imm11_5 = (lo >> 5) & 0x7f;
    let imm4_0 = lo & 0x1f;
    (insn & 0x01ff_f07f) | (imm11_5 << 25) | (imm4_0 << 7)
}

/// A PLT entry `distance` bytes before the slot it loads. `pads` selects the
/// psABI's landing pad style, for an image that promises Zicfilp's pads: the
/// entry opens with one, and jumps through t2, which needs none at the
/// target. An IPLT stub is the same code.
#[inline]
pub const fn plt_entry(distance: i64, rv32: bool, pads: bool) -> [u32; 4] {
    if pads {
        let distance = distance.wrapping_sub(PAD_SIZE as i64);
        [
            0x0000_0017,                                                          // lpad 0
            patch_hi20(0x0000_0397, distance),                                    // auipc t2, %pcrel_hi(slot)
            patch_lo12_i(if rv32 { 0x0003_a383 } else { 0x0003_b383 }, distance), // l[w|d] t2, %pcrel_lo(slot)(t2)
            0x0003_8367,                                                          // jalr t1, t2
        ]
    } else {
        [
            patch_hi20(0x0000_0e17, distance), // auipc t3, %pcrel_hi(slot)
            patch_lo12_i(if rv32 { 0x000e_2e03 } else { 0x000e_3e03 }, distance), // l[w|d] t3, %pcrel_lo(slot)(t3)
            0x000e_0367,                       // jalr t1, t3
            0x0000_0013,                       // nop
        ]
    }
}

/// The bytes of the `lpad` ahead of the `auipc` in a landing pad PLT entry.
pub const PAD_SIZE: u64 = 4;

/// Whether `count` 16-byte RV64 stubs reach their 8-byte slots with an
/// `auipc` pair (±2 GiB). The displacement decreases by 8 per stub, so the
/// two ends bound it. A single stub only has to reach the first slot.
pub fn stubs_reach(stubs: u64, slots: u64, count: u64) -> bool {
    let first = slots.wrapping_sub(stubs) as i64;
    let last = first.wrapping_sub(8i64.wrapping_mul(count.saturating_sub(1) as i64));
    [first, last].iter().all(|&v| i32::try_from(v.wrapping_add(0x800)).is_ok())
}

/// Apply a byte or six-bit label relocation, retaining the top bits for SET6/SUB6.
#[inline(always)]
pub fn label8(kind: u32, prior: u8, value: u8) -> u8 {
    use bald_elf_types::{R_RISCV_ADD8, R_RISCV_SET6, R_RISCV_SET8, R_RISCV_SUB8};
    match kind {
        R_RISCV_ADD8 => prior.wrapping_add(value),
        R_RISCV_SUB8 => prior.wrapping_sub(value),
        R_RISCV_SET8 => value,
        R_RISCV_SET6 => (prior & 0xc0) | (value & 0x3f),
        _ => (prior & 0xc0) | (prior.wrapping_sub(value) & 0x3f),
    }
}

/// Apply the halfword relocation selected by the caller.
#[inline(always)]
pub fn label16(kind: u32, prior: u16, value: u16) -> u16 {
    use bald_elf_types::{R_RISCV_ADD16, R_RISCV_SUB16};
    match kind {
        R_RISCV_ADD16 => prior.wrapping_add(value),
        R_RISCV_SUB16 => prior.wrapping_sub(value),
        _ => value,
    }
}

/// Apply the word relocation selected by the caller.
#[inline(always)]
pub fn label32(kind: u32, prior: u32, value: u32) -> u32 {
    use bald_elf_types::{R_RISCV_ADD32, R_RISCV_SUB32};
    match kind {
        R_RISCV_ADD32 => prior.wrapping_add(value),
        R_RISCV_SUB32 => prior.wrapping_sub(value),
        _ => value,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stub_reach_checks_the_last_slot() {
        let stubs = (1 << 31) + 0x800;
        assert!(stubs_reach(stubs, 0, 1));
        assert!(!stubs_reach(stubs, 0, 2));
    }

    #[test]
    fn padding_bounds_cover_signed_addends_and_deletion_width() {
        for addend in [i64::MIN, -4, -1, 1, 3, i64::MAX] {
            assert_eq!(padding_alignment(addend, 0, u64::MAX), None);
        }
        assert_eq!(padding_alignment(6, 2, 8), Some(8));
        assert_eq!(padding_alignment(6, 2, 7), None);
        assert_eq!(padding_alignment(0, 8, 8), Some(1));
        assert_eq!(padding_alignment(0, 10, 8), None);
        assert_eq!(padding_alignment(2, 1, 8), None);
        assert_eq!(padding_alignment(2, u32::MAX as u64 - 1, u64::MAX), None);
        assert_eq!(padding_alignment(u32::MAX as i64 - 1, 0, u64::MAX), Some(1 << 32));
    }

    #[test]
    fn paired_immediates_preserve_signed_low_part_carries() {
        for value in [-0x8000_0000, -4097, -2049, -2048, -1, 0, 2047, 2048, 4095, 0x7fff_f7ff] {
            // AUIPC t2 and LD t3, disp(t2), with stale immediate bits set.
            let hi = patch_hi20(0xffff_f397, value);
            let lo = patch_lo12_i(0xfff3_be03, value);
            assert_eq!(hi & 0xfff, 0x397);
            assert_eq!(lo & 0x000f_ffff, 0x3be03);
            let decoded_hi = (hi & 0xffff_f000) as i32 as i64;
            let decoded_lo = (lo as i32 >> 20) as i64;
            assert_eq!(decoded_hi + decoded_lo, value);
        }
        assert_eq!(patch_hi20(0x397, 2048), 0x1397);
        assert_eq!(patch_lo12_i(0x3be03, 2048), 0x8003_be03);
    }
}
