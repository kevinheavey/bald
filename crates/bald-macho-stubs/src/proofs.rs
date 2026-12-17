//! Stubs reach their slots from any address: the encoders never overflow,
//! and each displacement that fits its field decodes back to the slot.

use super::{encode_stub, write_objc_stub};
use bald_aarch64_encoding::adr_immediate;
use bald_macho_core::Arch;

fn word(out: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(out[at..at + 4].try_into().unwrap())
}

/// `adrp` at `pc` reaches `target`'s page whenever the page distance fits
/// its signed 21-bit page count.
fn check_adrp(instruction: u32, pc: u64, target: u64) {
    let pages = ((target & !0xfff).wrapping_sub(pc & !0xfff) as i64) >> 12;
    if (-(1 << 20)..1 << 20).contains(&pages) {
        let decoded = (pc & !0xfff).wrapping_add((adr_immediate(instruction) << 12) as u64);
        assert_eq!(decoded, target & !0xfff);
    }
}

/// An 8-byte-aligned slot's page offset, as the scaled `ldr` immediate.
fn check_ldr(instruction: u32, target: u64) {
    assert_eq!(u64::from((instruction >> 10) & 0xfff) * 8, target & 0xfff);
}

#[kani::proof]
fn arm64_stub_reaches_its_slot_from_any_address() {
    let (stub, slot): (u64, u64) = (kani::any(), kani::any());
    kani::assume(slot % 8 == 0);
    let mut out = [0u8; 12];
    let pages = ((slot & !0xfff).wrapping_sub(stub & !0xfff) as i64) >> 12;
    let result = encode_stub(&mut out, Arch::Arm64, 0, stub, slot);
    assert_eq!(result.is_some(), (-(1 << 20)..1 << 20).contains(&pages));
    if result.is_none() {
        return;
    }
    check_adrp(word(&out, 0), stub, slot);
    check_ldr(word(&out, 4), slot);
    assert_eq!(word(&out, 8), 0xd61f_0200);
}

#[kani::proof]
fn x86_64_stub_reaches_its_slot_from_any_address() {
    let (stub, slot): (u64, u64) = (kani::any(), kani::any());
    let mut out = [0u8; 6];
    let result = encode_stub(&mut out, Arch::X86_64, 0, stub, slot);
    assert_eq!(out[..2], [0xff, 0x25]);
    // jmpq *rel(%rip) is relative to the end of the six-byte instruction.
    let distance = slot.wrapping_sub(stub.wrapping_add(6)) as i64;
    assert_eq!(result.is_some(), i32::try_from(distance).is_ok());
    if result.is_some() {
        let rel = i32::from_le_bytes(out[2..6].try_into().unwrap());
        assert_eq!(stub.wrapping_add(6).wrapping_add(i64::from(rel) as u64), slot);
    }
}

#[kani::proof]
fn arm_stub_reaches_its_slot_from_any_address() {
    let (stub, slot): (u32, u32) = (kani::any(), kani::any());
    let mut out = [0u8; 16];
    encode_stub(&mut out, Arch::Arm, 0, u64::from(stub), u64::from(slot)).unwrap();
    // `add r12, pc, r12` at stub + 4 reads pc as stub + 12.
    assert_eq!(stub.wrapping_add(12).wrapping_add(word(&out, 12)), slot);
}

#[kani::proof]
fn objc_stub_reaches_its_selector_and_dispatcher_from_any_address() {
    let (stub, selector, slot): (u64, u64, u64) = (kani::any(), kani::any(), kani::any());
    kani::assume(selector % 8 == 0 && slot % 8 == 0);
    let mut out = [0u8; 32];
    write_objc_stub(&mut out, 0, stub, selector, slot);
    check_adrp(word(&out, 0), stub, selector);
    check_ldr(word(&out, 4), selector);
    check_adrp(word(&out, 8), stub.wrapping_add(8), slot);
    check_ldr(word(&out, 12), slot);
}
