//! The type units of `-fdebug-types-section`: each is a COMDAT group's, of
//! which a link keeps one copy.
use bald_elf_replace_elf::{u16_at, u32_at, u64_at};
use bald_elf_replace_object::Object;
use rustc_hash::FxHashSet;

const DW_UT_TYPE: u8 = 2;

/// The signature of the DWARF 5 type unit that `unit` starts with.
fn signature(unit: &[u8]) -> Option<u64> {
    (u16_at(unit, 4) == Some(5) && unit.get(6) == Some(&DW_UT_TYPE)).then_some(())?;
    u64_at(unit, 12)
}

/// The signature of the type unit that `section` of `object` is a group's copy of.
pub(crate) fn grouped(object: &Object<'_>, section: usize) -> Option<u64> {
    object.group_of[section].filter(|&group| object.groups[group].comdat)?;
    (object.section_name(section) == b".debug_info").then_some(())?;
    signature(object.elf.bytes(section)?)
}

/// The signatures of the type units in `info`, a whole `.debug_info`.
pub(crate) fn held(info: &[u8]) -> Result<FxHashSet<u64>, String> {
    let (mut held, mut at) = (FxHashSet::default(), 0);
    while let Some(length) = u32_at(info, at) {
        if length == u32::MAX {
            return Err("64-bit DWARF is not re-placed".into());
        }
        held.extend(signature(&info[at..]));
        at += 4 + length as usize;
    }
    Ok(held)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn type_units_are_told_by_their_signatures() {
        let unit = |version: u8, kind: u8, signature: u64| {
            let mut unit = vec![24, 0, 0, 0, version, 0, kind, 8, 0, 0, 0, 0];
            unit.extend_from_slice(&signature.to_le_bytes());
            unit.resize(28, 0);
            unit
        };
        let info = [unit(5, 2, 7), unit(5, 1, 8), unit(4, 2, 9), unit(5, 2, 10)].concat();
        assert_eq!(held(&info).unwrap(), [7, 10].into_iter().collect());
        assert!(held(&[0xff; 40]).is_err());
        assert_eq!(signature(&info[..16]), None);
    }
}
