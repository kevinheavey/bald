//! Instructions that Bald adds to reach a target.
use crate::{Failure, fits_signed, output_field};
use bald_aarch64_encoding::{patch_adr, patch_field};
use bald_binary_read::endian::{ByteOrder, Le};

/// `br x16`. IP0/x16 is the platform ABI's intra-procedure-call scratch
/// register, so a thunk is transparent to both B tail calls and BL calls
/// (whose link register already names the real caller continuation).
const BR_X16: u32 = 0xd61f_0200;

/// Write three instructions at the start of `file`, and nothing else.
#[inline]
fn write_three(file: &mut [u8], first: u32, second: u32, third: u32) -> Result<(), Failure> {
    if file.len() < 12 {
        return Err(Failure::Outside(12));
    }
    Le::put_at::<u32>(file, 0, first);
    Le::put_at::<u32>(file, 4, second);
    Le::put_at::<u32>(file, 8, third);
    Ok(())
}

/// `adrp x16, target` at `thunk_rva`.
#[inline]
fn adrp_x16(thunk_rva: u64, target_rva: u64) -> Result<u32, Failure> {
    let pages = (target_rva >> 12) as i64 - (thunk_rva >> 12) as i64;
    if !(-(1i64 << 20)..1i64 << 20).contains(&pages) {
        return Err(Failure::Overflow(i128::from(pages)));
    }
    Ok(patch_adr(0x9000_0010, pages))
}

/// `adrp x16, target; add x16, x16, #pageoff; br x16`.
pub fn write_arm64_range(file: &mut [u8], thunk_rva: u64, target_rva: u64) -> Result<(), Failure> {
    let adrp = adrp_x16(thunk_rva, target_rva)?;
    let add = patch_field(0x9100_0210, 10, 12, (target_rva & 0xfff) as u32);
    write_three(file, adrp, add, BR_X16)
}

/// Jump to the absolute address `value`, which must fit 32 bits:
/// `movz x16, #lo; movk x16, #hi, lsl #16; br x16`.
pub fn write_arm64_absolute(file: &mut [u8], value: u64) -> Result<(), Failure> {
    if value > 0xffff_ffff {
        return Err(Failure::Overflow(i128::from(value)));
    }
    let value = value as u32;
    let movz = 0xd280_0010 | ((value & 0xffff) << 5);
    let movk = 0xf2a0_0010 | ((value >> 16) << 5);
    write_three(file, movz, movk, BR_X16)
}

/// The bytes of a direct jump from `entry` to `body`, and how many there are:
/// `b body` for ARM64, else `jmp body`.
pub fn jump(arm64: bool, entry: u64, body: u64) -> Result<([u8; 5], usize), Failure> {
    let distance = body.wrapping_sub(entry) as i64;
    let mut bytes = [0u8; 5];
    if arm64 {
        if distance & 3 != 0 {
            return Err(Failure::Misaligned(distance));
        }
        if !fits_signed(distance, 28) {
            return Err(Failure::Overflow(i128::from(distance)));
        }
        let word = patch_field(0x1400_0000, 0, 26, (distance >> 2) as u32);
        *output_field::<4>(&mut bytes, 0)? = word.to_le_bytes();
        return Ok((bytes, 4));
    }
    let distance = i128::from(distance) - 5;
    if !(-(1i128 << 31)..1i128 << 31).contains(&distance) {
        return Err(Failure::Overflow(distance));
    }
    bytes[0] = 0xe9;
    *output_field::<4>(&mut bytes, 1)? = (distance as u32).to_le_bytes();
    Ok((bytes, 5))
}
