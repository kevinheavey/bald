//! Windows ARM64 resolver: preserve x0-x8, q0-q7 and the caller's LR.

use crate::write::{Checked, Fault, put, sum};
use bald_aarch64_encoding::{patch_adr, patch_field};

#[rustfmt::skip]
pub(super) const RESOLVER: [u8; 116] = [
    0xfd, 0x7b, 0xb2, 0xa9, // stp x29, x30, [sp, #-224]!
    0xfd, 0x03, 0x00, 0x91, // mov x29, sp
    0xe0, 0x07, 0x01, 0xa9, // stp x0, x1, [sp, #16]
    0xe2, 0x0f, 0x02, 0xa9, // stp x2, x3, [sp, #32]
    0xe4, 0x17, 0x03, 0xa9, // stp x4, x5, [sp, #48]
    0xe6, 0x1f, 0x04, 0xa9, // stp x6, x7, [sp, #64]
    0xe8, 0x2b, 0x00, 0xf9, // str x8, [sp, #80]
    0xe0, 0x07, 0x03, 0xad, // stp q0, q1, [sp, #96]
    0xe2, 0x0f, 0x04, 0xad, // stp q2, q3, [sp, #128]
    0xe4, 0x17, 0x05, 0xad, // stp q4, q5, [sp, #160]
    0xe6, 0x1f, 0x06, 0xad, // stp q6, q7, [sp, #192]
    0xe1, 0x03, 0x11, 0xaa, // mov x1, x17
    0x00, 0x00, 0x00, 0x90, // adrp x0, descriptor
    0x00, 0x00, 0x00, 0x91, // add x0, x0, descriptor
    0x02, 0x00, 0x00, 0x90, // adrp x2, helper
    0x42, 0x00, 0x00, 0x91, // add x2, x2, helper
    0x40, 0x00, 0x3f, 0xd6, // blr x2
    0xf0, 0x03, 0x00, 0xaa, // mov x16, x0
    0xe6, 0x1f, 0x46, 0xad, // ldp q6, q7, [sp, #192]
    0xe4, 0x17, 0x45, 0xad, // ldp q4, q5, [sp, #160]
    0xe2, 0x0f, 0x44, 0xad, // ldp q2, q3, [sp, #128]
    0xe0, 0x07, 0x43, 0xad, // ldp q0, q1, [sp, #96]
    0xe8, 0x2b, 0x40, 0xf9, // ldr x8, [sp, #80]
    0xe6, 0x1f, 0x44, 0xa9, // ldp x6, x7, [sp, #64]
    0xe4, 0x17, 0x43, 0xa9, // ldp x4, x5, [sp, #48]
    0xe2, 0x0f, 0x42, 0xa9, // ldp x2, x3, [sp, #32]
    0xe0, 0x07, 0x41, 0xa9, // ldp x0, x1, [sp, #16]
    0xfd, 0x7b, 0xce, 0xa8, // ldp x29, x30, [sp], #224
    0x00, 0x02, 0x1f, 0xd6, // br x16
];
/// The pairs of instructions that take the addresses of the descriptor and
/// the helper.
pub(super) const DESCRIPTOR: u64 = 48;
pub(super) const HELPER: u64 = 56;

/// `adrp` and `add` at `at`, which take the address `target`.
pub(super) fn address(bytes: &mut [u8], at: u64, rva: u64, target: u64, register: u32) -> Checked<()> {
    let from = sum(rva, at)?;
    let page = (target >> 12) as i64 - (from >> 12) as i64;
    if !(-(1 << 20)..1 << 20).contains(&page) {
        return Err(Fault::Page);
    }
    let adrp = patch_adr(0x9000_0000 | register, page);
    let add = patch_field(0x9100_0000 | register << 5 | register, 10, 12, target as u32);
    put(bytes, at, &adrp.to_le_bytes())?;
    put(bytes, sum(at, 4)?, &add.to_le_bytes())
}

/// Take the slot's address in x17 and branch to the resolver.
pub(super) fn thunk(bytes: &mut [u8], at: u64, rva: u64, slot: u64, resolver: u64) -> Checked<()> {
    address(bytes, at, rva, slot, 17)?;
    let at = sum(at, 8)?;
    let delta = resolver.wrapping_sub(sum(rva, at)?) as i64;
    if delta & 3 != 0 || !(-(1 << 27)..1 << 27).contains(&delta) {
        return Err(Fault::Branch);
    }
    let branch = patch_field(0x1400_0000, 0, 26, (delta >> 2) as u32);
    put(bytes, at, &branch.to_le_bytes())
}

// LLVM SEH encoding for the unchanged 116-byte resolver: FP/LR frame224, epilogue instruction27.
pub(super) const UNWIND: &[u8] = b"\x1d\x00\x40\x10\x1b\x00\xc0\x00\xe1\x9b\xe4\x9b\xe3\xe4\xe3\xe3";
