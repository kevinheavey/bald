//! ARM and Thumb instruction fields shared by partial and final Mach-O links.
pub fn arm_mov_imm(word: u32, thumb: bool) -> u16 {
    if thumb {
        (((word & 0xf) << 12) | ((word & 0x0400) << 1) | ((word >> 20) & 0x0700) | ((word >> 16) & 0xff)) as u16
    } else {
        (((word >> 4) & 0xf000) | (word & 0x0fff)) as u16
    }
}

pub fn arm_set_mov_imm(word: u32, thumb: bool, value: u16) -> u32 {
    let value = u32::from(value);
    if thumb {
        (word & !0x70ff_040f)
            | ((value >> 12) & 0xf)
            | ((value >> 1) & 0x0400)
            | ((value & 0x0700) << 20)
            | ((value & 0xff) << 16)
    } else {
        (word & !0x000f_0fff) | ((value & 0xf000) << 4) | (value & 0x0fff)
    }
}

pub fn arm_branch_disp(word: u32, thumb: bool) -> i64 {
    if thumb {
        let s = (word >> 10) & 1;
        let i1 = 1 ^ s ^ ((word >> 29) & 1);
        let i2 = 1 ^ s ^ ((word >> 27) & 1);
        let bits = (s << 24) | (i1 << 23) | (i2 << 22) | ((word & 0x3ff) << 12) | ((word >> 15) & 0xffe);
        i64::from((bits << 7) as i32 >> 7)
    } else {
        let disp = i64::from((word << 8) as i32 >> 6);
        disp + if word & 0xfe00_0000 == 0xfa00_0000 { i64::from((word >> 23) & 2) } else { 0 }
    }
}

pub fn arm_set_branch_disp(word: u32, thumb: bool, blx: bool, disp: i128) -> Option<u32> {
    let limit = if thumb { 1 << 24 } else { 1 << 25 };
    let alignment = if thumb != blx { 2 } else { 4 };
    if !(-limit..limit).contains(&disp) || disp % alignment != 0 {
        return None;
    }
    let bits = disp as u32;
    if thumb {
        let s = (bits >> 24) & 1;
        let j1 = 1 ^ s ^ ((bits >> 23) & 1);
        let j2 = 1 ^ s ^ ((bits >> 22) & 1);
        Some(
            (word & !0x2fff_07ff)
                | (s << 10)
                | ((bits >> 12) & 0x3ff)
                | (j1 << 29)
                | (j2 << 27)
                | ((bits & 0xffe) << 15),
        )
    } else if blx {
        Some((word & !0x01ff_ffff) | ((bits & 2) << 23) | ((bits >> 2) & 0x00ff_ffff))
    } else {
        Some((word & 0xff00_0000) | ((bits >> 2) & 0x00ff_ffff))
    }
}

pub const IMPORT_STUB_SIZE: usize = 16;
pub const OBJC_STUB_SIZE: usize = 32;
pub const THUMB_TAIL_SIZE: usize = 8;

/// B.W, unlike BL, has no interworking equivalent that preserves LR.
pub fn is_thumb_tail(word: u32) -> bool {
    word & 0xd000_0000 == 0x9000_0000
}

/// BX PC switches to ARM at the next word. Its non-linking branch sees
/// PC at the veneer address + 12 and jumps to the ordinary ARM stub.
pub fn thumb_tail_entry(address: u64, stub: u64) -> Option<[u8; THUMB_TAIL_SIZE]> {
    let disp = i128::from(stub) - i128::from(address) - 12;
    let branch = arm_set_branch_disp(0xea00_0000, false, false, disp)?;
    let mut bytes = [0x78, 0x47, 0x00, 0xbf, 0, 0, 0, 0];
    bytes[4..].copy_from_slice(&branch.to_le_bytes());
    Some(bytes)
}

pub const ARM_TO_THUMB_SIZE: usize = 16;

/// Enter Thumb code from an ARM branch that cannot switch state itself: a
/// tail jump, or a conditional call, whose LR this leaves alone. IP is free
/// at a call or a tail jump.
pub fn arm_to_thumb_entry(address: u64, target: u64) -> [u8; ARM_TO_THUMB_SIZE] {
    // ADD reads PC two instructions past itself.
    let disp = (target as u32 | 1).wrapping_sub(address as u32).wrapping_sub(16);
    let code = [
        arm_set_mov_imm(0xe300_c000, false, disp as u16), // movw ip, #:lower16:disp
        arm_set_mov_imm(0xe340_c000, false, (disp >> 16) as u16), // movt ip, #:upper16:disp
        0xe08f_c00c,                                      // add ip, pc, ip
        0xe12f_ff1c,                                      // bx ip
    ];
    let mut bytes = [0; ARM_TO_THUMB_SIZE];
    for (slot, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(code) {
        *slot = word.to_le_bytes();
    }
    bytes
}

/// Switch BL/BLX when a call crosses instruction sets. B.W and B cannot
/// switch state without a veneer, and must never become calls.
pub fn branch_opcode(raw: u32, thumb: bool, target_thumb: bool) -> Option<u32> {
    if thumb {
        match raw & 0xd000_0000 {
            0xc000_0000 | 0xd000_0000 => Some((raw & !0x1000_0000) | (u32::from(target_thumb) << 28)),
            0x9000_0000 if target_thumb => Some(raw),
            _ => None,
        }
    } else if target_thumb {
        (raw >> 24 == 0xeb || raw >> 25 == 0x7d).then_some(0xfa00_0000)
    } else if raw >> 25 == 0x7d {
        Some(0xeb00_0000)
    } else {
        Some(raw)
    }
}

/// Select an entry address and instruction set for an imported branch.
/// A Thumb tail jump needs its own non-linking path into the ARM stub.
#[inline(always)]
pub fn import_entry(raw: u32, thumb: bool, stub: u64, veneer: impl FnOnce() -> Option<u64>) -> (Option<u64>, bool) {
    let tail = thumb && is_thumb_tail(raw);
    let entry = if tail { veneer() } else { Some(stub) };
    (entry, tail)
}

#[inline(always)]
pub fn branch_bias(thumb: bool) -> i64 {
    if thumb { 4 } else { 8 }
}

/// Apply the Thumb BLX alignment rule after adding the pipeline bias.
#[inline(always)]
pub fn branch_pc(biased: i64, thumb: bool, target_thumb: bool) -> i64 {
    if thumb && !target_thumb { biased & !3 } else { biased }
}

#[cfg(kani)]
mod proofs;
