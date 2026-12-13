//! Compressed control flow in RV64C. C.JAL is an RV32 instruction.
//! Only a tail call may lose both the AUIPC and the JALR here.
use crate::Error;
use object::elf;

pub(super) fn jump_prefix(bytes: &[u8]) -> bool {
    matches!(bytes, [lo, hi, ..] if lo & 3 == 1 && hi & 0xe0 == 0xa0)
}

pub(super) fn jump(inst: u16) -> i64 {
    // CJ immediate: 11, 4, 9:8, 10, 6, 7, 3:1, 5.
    let bits = ((inst >> 1) & 0x800)
        | ((inst >> 7) & 0x10)
        | ((inst >> 1) & 0x300)
        | ((inst << 2) & 0x400)
        | ((inst >> 1) & 0x40)
        | ((inst << 1) & 0x80)
        | ((inst >> 2) & 0xe)
        | ((inst << 3) & 0x20);
    i64::from(((bits << 4) as i16) >> 4)
}

fn branch(inst: u16) -> i64 {
    // CB immediate: 8, 4:3, 7:6, 2:1, 5.
    let bits =
        ((inst >> 4) & 0x100) | ((inst >> 7) & 0x18) | ((inst << 1) & 0xc0) | ((inst >> 2) & 6) | ((inst << 3) & 0x20);
    i64::from(((bits << 7) as i16) >> 7)
}

pub(super) fn displacement(kind: u32, old: &[u8], new: &[u8]) -> Result<i64, Error> {
    let before = u16::from_le_bytes(old.try_into().unwrap());
    let after = u16::from_le_bytes(new.try_into().unwrap());
    if kind == elf::R_RISCV_RVC_JUMP {
        if before != 0xa001 || !jump_prefix(new) {
            return Err("invalid C.J opcode".into());
        }
        Ok(jump(after))
    } else {
        if !matches!(before & 0xe003, 0xc001 | 0xe001) || after & 0xe383 != before {
            return Err("invalid compressed branch or register".into());
        }
        Ok(branch(after))
    }
}

#[cfg(test)]
mod tests {
    use super::{branch, jump};

    #[test]
    fn signed_compressed_displacement_limits() {
        assert_eq!(jump(0xb001), -2048);
        assert_eq!(jump(0xaffd), 2046);
        assert_eq!(jump(0xbffd), -2);
        assert_eq!(branch(0xd001), -256);
        assert_eq!(branch(0xec7d), 254);
        assert_eq!(branch(0xfffd), -2);
    }
}
