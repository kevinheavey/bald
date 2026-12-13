//! Check resolved ARMv7 control transfers by decoding their destination,
//! including the T bit and the distinct PC biases of A32 and T32.
use crate::{Error, Unsupported};
use object::elf;

fn word_delta(word: u32) -> i64 {
    i64::from(((word << 8) as i32) >> 6)
}

fn a32(word: u32, thumb: bool) -> Result<i64, Error> {
    let correct_opcode = if thumb { word >> 25 == 0x7d } else { word >> 24 == 0xeb };
    if !correct_opcode {
        return Err("wrong A32 BL/BLX state".into());
    }
    let h = if thumb { (word >> 23) & 2 } else { 0 };
    Ok(word_delta(word) + i64::from(h))
}

fn t32(word: u32, thumb: bool) -> Result<i64, Error> {
    let first = word & 0xffff;
    let second = word >> 16;
    if first & 0xf800 != 0xf000
        || second & 0xc000 != 0xc000
        || (second & 0x1000 != 0) != thumb
        || !thumb && second & 1 != 0
    {
        return Err("wrong T32 BL/BLX state".into());
    }
    // Sign, NOT(J1 XOR sign), NOT(J2 XOR sign), imm10, imm11, 0.
    let sign = (first >> 10) & 1;
    let i1 = (second >> 13 ^ sign ^ 1) & 1;
    let i2 = (second >> 11 ^ sign ^ 1) & 1;
    let bits = sign << 24 | i1 << 23 | i2 << 22 | (first & 0x3ff) << 12 | (second & 0x7ff) << 1;
    Ok(i64::from(((bits << 7) as i32) >> 7))
}

fn mov(old: u32, new: u32, thumb: bool, high: bool) -> Result<u32, Error> {
    let (opcode, rd, mask) = match (thumb, high) {
        (false, false) => (0xe300_0000, 12, 0x000f_0fff),
        (false, true) => (0xe340_0000, 12, 0x000f_0fff),
        (true, false) => (0xf240, 24, 0x70ff_040f),
        (true, true) => (0xf2c0, 24, 0x70ff_040f),
    };
    if old & !(15 << rd) != opcode || old >> rd & 15 == 15 {
        return Err(Unsupported("expected MOVW/MOVT with zero addend".into()));
    }
    if new & !mask != old {
        return Err("changed MOVW/MOVT register or opcode".into());
    }
    Ok(if thumb {
        (new & 15) << 12 | (new & 0x400) << 1 | (new >> 20) & 0x700 | (new >> 16) & 0xff
    } else {
        (new >> 4) & 0xf000 | new & 0xfff
    })
}

pub(super) fn field(
    kind: u32,
    (symbol, ty): (u32, u8),
    old: u32,
    new: u32,
    place: u32,
    state: Option<bool>,
) -> Result<(), Error> {
    let Some(thumb) = state else {
        if kind != elf::R_ARM_ABS32 || !place.is_multiple_of(4) || ty == elf::STT_FUNC && old != 0 {
            return Err(Unsupported("ARM data field".into()));
        }
        if new != symbol.wrapping_add(old) {
            return Err("wrong ARM pointer or Thumb bit".into());
        }
        return Ok(());
    };
    if !place.is_multiple_of(if thumb { 2 } else { 4 }) {
        return Err(Unsupported("unaligned ARM field".into()));
    }
    if kind == elf::R_ARM_JUMP24 {
        // A direct A32 tail call cannot change the instruction set or
        // write LR. Accept only unconditional B with implicit addend -8.
        if thumb || ty != elf::STT_FUNC || symbol & 1 != 0 || old != 0xeaff_fffe {
            return Err(Unsupported("noncanonical ARM tail call".into()));
        }
        if new >> 24 != 0xea || i64::from(place) + 8 + word_delta(new) != i64::from(symbol) {
            return Err("wrong ARM tail call".into());
        }
    } else if matches!(kind, elf::R_ARM_CALL | elf::R_ARM_THM_PC22) {
        let to_thumb = symbol & 1 != 0;
        // The narrow profile admits the canonical implicit addends -8
        // and -4 only. BLX from Thumb uses a word-aligned PC.
        let (base, delta) = match (thumb, kind, old, ty) {
            (true, elf::R_ARM_THM_PC22, 0xfffe_f7ff, elf::STT_FUNC) => {
                let pc = i64::from(place) + 4;
                (if to_thumb { pc } else { pc & !3 }, t32(new, to_thumb)?)
            }
            (false, elf::R_ARM_CALL, 0xebff_fffe, elf::STT_FUNC) => (i64::from(place) + 8, a32(new, to_thumb)?),
            _ => return Err(Unsupported("noncanonical ARM call".into())),
        };
        if base + delta != i64::from(symbol & !1) {
            return Err("wrong ARM call target".into());
        }
    } else {
        let high = match (thumb, kind, ty) {
            (false, elf::R_ARM_MOVW_ABS_NC, elf::STT_OBJECT) | (true, elf::R_ARM_THM_MOVW_ABS_NC, elf::STT_OBJECT) => {
                false
            }
            (false, elf::R_ARM_MOVT_ABS, elf::STT_OBJECT) | (true, elf::R_ARM_THM_MOVT_ABS, elf::STT_OBJECT) => true,
            _ => return Err(Unsupported(format!("ARM relocation {kind}"))),
        };
        if mov(old, new, thumb, high)? != if high { symbol >> 16 } else { symbol & 0xffff } {
            return Err("wrong ARM MOVW/MOVT address".into());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{a32, mov, t32};
    #[test]
    fn signed_call_and_split_immediate_limits() {
        assert_eq!(a32(0xeb80_0000, false).unwrap(), -(1 << 25));
        assert_eq!(a32(0xeb7f_ffff, false).unwrap(), (1 << 25) - 4);
        assert_eq!(a32(0xfb7f_ffff, true).unwrap(), (1 << 25) - 2);
        assert_eq!(t32(0xd000_f400, true).unwrap(), -(1 << 24));
        assert_eq!(t32(0xd7ff_f3ff, true).unwrap(), (1 << 24) - 2);
        assert_eq!(t32(0xc7fe_f3ff, false).unwrap(), (1 << 24) - 4);
        assert_eq!(t32(0xfffe_f7ff, true).unwrap(), -4);
        assert_eq!(mov(0xf240, 0x70ff_f64f, true, false).unwrap(), 65535);
        assert_eq!(mov(0xe340_0000, 0xe34f_0fff, false, true).unwrap(), 65535);
    }

    // One fixed register and zero implicit addend. Split the target
    // into distinct halves, exercising every immediate in each encoding.
    #[test]
    fn all_mov_immediates() {
        use object::elf;
        for target in 0..=u16::MAX {
            let address = u32::from(target) * 65536 + u32::from(!target);
            for (kind, old, thumb, high) in [
                (elf::R_ARM_MOVW_ABS_NC, 0xe300_1000, false, false),
                (elf::R_ARM_MOVT_ABS, 0xe340_1000, false, true),
                (elf::R_ARM_THM_MOVW_ABS_NC, 0x0100_f240, true, false),
                (elf::R_ARM_THM_MOVT_ABS, 0x0100_f2c0, true, true),
            ] {
                let imm = u32::from(if high { target } else { !target });
                let bits = if thumb {
                    (imm / 4096) | ((imm / 2048 % 2) << 10) | ((imm / 256 % 8) << 28) | ((imm % 256) << 16)
                } else {
                    ((imm / 4096) << 16) | (imm % 4096)
                };
                let check = |addr| super::field(kind, (addr, elf::STT_OBJECT), old, old | bits, 0x8000, Some(thumb));
                check(address).unwrap();
                if target == 0 {
                    for bit in 0..16 {
                        assert!(check(address ^ (1 << (bit + if high { 16 } else { 0 }))).is_err());
                    }
                }
            }
        }
    }

    #[test]
    fn unconditional_tail_call_stays_in_arm_state() {
        use object::elf;
        let check = |address, word| {
            super::field(elf::R_ARM_JUMP24, (address, elf::STT_FUNC), 0xeaff_fffe, word, 0x1ff_fff8, Some(false))
        };
        assert!(check(0, 0xea80_0000).is_ok());
        assert!(check(0x3ff_fffc, 0xea7f_ffff).is_ok());
        assert!(check(1, 0xea80_0000).is_err());
        assert!(check(0, 0xeb80_0000).is_err());
        assert!(check(4, 0xea80_0000).is_err());
    }
}
