//! Code that reaches a function through its import address table slot.
//! Every writer checks a whole thunk before it changes a byte, and leaves
//! any padding after it alone.

use bald_aarch64_encoding::{patch_adr, patch_field};
use bald_binary_read::endian::{ByteOrder, Le};
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Room,
    Address,
    Reach,
    Page,
    Slot,
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Room => "a PE import thunk is longer than its place",
            Self::Address => "PE import-thunk RVA overflows u64",
            Self::Reach => "PE import thunk cannot reach its target",
            Self::Page => "PE ARM64 import thunk cannot reach its IAT page",
            Self::Slot => "PE ARM64 IAT slot is not eight-byte aligned",
        })
    }
}
impl std::error::Error for Fault {}

/// Bytes in a check thunk that branches to the call helper, and in one that
/// takes the helper's address.
pub const CHECK: usize = 20;
pub const CHECK_EXTENDED: usize = 28;

/// Pages from the instruction at `from` to `target`.
fn pages(from: u64, target: u64) -> i64 {
    (target >> 12) as i64 - (from >> 12) as i64
}
fn adrp(register: u32, from: u64, target: u64) -> u32 {
    patch_adr(0x9000_0000 | register, pages(from, target))
}
/// `add` of `target`'s offset in its page.
fn add(register: u32, target: u64) -> u32 {
    patch_field(0x9100_0000 | register << 5 | register, 10, 12, target as u32)
}
/// `ldr` of the slot at `slot`, whose page the register holds.
fn load(register: u32, slot: u64) -> u32 {
    patch_field(0xf940_0000 | register << 5 | register, 10, 12, (slot >> 3) as u32 & 0x1ff)
}

/// A jump through the slot at `slot`: RIP-relative on AMD64, page-relative
/// on ARM64.
pub fn write_import_thunk(code: &mut [u8], arm64: bool, rva: u64, slot: u64) -> Result<(), Fault> {
    if arm64 { write_arm64(code, rva, slot) } else { write_amd64(code, rva, slot) }
}

fn write_arm64(code: &mut [u8], rva: u64, slot: u64) -> Result<(), Fault> {
    if code.len() < 12 {
        return Err(Fault::Room);
    }
    if !(-(1 << 20)..1 << 20).contains(&pages(rva, slot)) {
        return Err(Fault::Page);
    }
    if slot & 7 != 0 {
        return Err(Fault::Slot);
    }
    Le::put_at::<u32>(code, 0, adrp(16, rva, slot));
    Le::put_at::<u32>(code, 4, load(16, slot));
    Le::put_at::<u32>(code, 8, 0xd61f_0200); // br x16
    Ok(())
}

fn write_amd64(code: &mut [u8], rva: u64, slot: u64) -> Result<(), Fault> {
    if code.len() < 6 {
        return Err(Fault::Room);
    }
    let Some(end) = rva.checked_add(6) else { return Err(Fault::Address) };
    let (Ok(end), Ok(slot)) = (i64::try_from(end), i64::try_from(slot)) else { return Err(Fault::Reach) };
    let Ok(distance) = i32::try_from(slot - end) else { return Err(Fault::Reach) };
    Le::put_at::<u16>(code, 0, 0x25ff);
    Le::put_at::<i32>(code, 2, distance);
    Ok(())
}

/// An x86 jump through the slot at the address `slot`, which the loader
/// moves with the image.
pub fn write_i386(code: &mut [u8], slot: u32) -> Result<(), Fault> {
    if code.len() < 6 {
        return Err(Fault::Room);
    }
    Le::put_at::<u16>(code, 0, 0x25ff);
    Le::put_at::<u32>(code, 2, slot);
    Ok(())
}

/// An ARM64EC check thunk: it loads the slot `iat` in x11, takes the address
/// of the exit thunk in x10, and goes to the call helper, by a branch or, in
/// the longer form, through x16. RVAs are below 4 GiB.
pub fn write_check(code: &mut [u8], rva: u64, iat: u64, exit: u64, helper: u64) -> Result<(), Fault> {
    if iat & 7 != 0 {
        return Err(Fault::Slot);
    }
    let reach = helper as i64 - (rva + 16) as i64;
    if code.len() == CHECK {
        if reach & 3 != 0 || !(-(1 << 27)..1 << 27).contains(&reach) {
            return Err(Fault::Reach);
        }
        write_loads(code, rva, iat, exit);
        Le::put_at::<u32>(code, 16, patch_field(0x1400_0000, 0, 26, (reach >> 2) as u32));
        Ok(())
    } else if code.len() == CHECK_EXTENDED {
        write_loads(code, rva, iat, exit);
        Le::put_at::<u32>(code, 16, adrp(16, rva + 16, helper));
        Le::put_at::<u32>(code, 20, add(16, helper));
        Le::put_at::<u32>(code, 24, 0xd61f_0200); // br x16
        Ok(())
    } else {
        Err(Fault::Room)
    }
}

/// The arguments of the call helper.
fn write_loads(code: &mut [u8], rva: u64, iat: u64, exit: u64) {
    Le::put_at::<u32>(code, 0, adrp(11, rva, iat));
    Le::put_at::<u32>(code, 4, load(11, iat));
    Le::put_at::<u32>(code, 8, adrp(10, rva + 8, exit));
    Le::put_at::<u32>(code, 12, add(10, exit));
}
