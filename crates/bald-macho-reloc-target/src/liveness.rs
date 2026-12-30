//! Extra literal atoms addressed through a local symbol and an addend.
use bald_binary_read::{read_i32_le, read_i64_le, read_u32_le};
use bald_macho_atom_lookup::AtomLookup;
use bald_macho_ids::InputSectionId;
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_types::{
    ARM_RELOC_VANILLA, ARM64_RELOC_AUTHENTICATED_POINTER, ARM64_RELOC_BRANCH26, ARM64_RELOC_PAGE21,
    ARM64_RELOC_PAGEOFF12, ARM64_RELOC_SUBTRACTOR, ARM64_RELOC_UNSIGNED, CPU_TYPE_ARM, CPU_TYPE_ARM64, CPU_TYPE_X86_64,
    S_CSTRING_LITERALS, X86_64_RELOC_BRANCH, X86_64_RELOC_SIGNED, X86_64_RELOC_SIGNED_1, X86_64_RELOC_SIGNED_2,
    X86_64_RELOC_SIGNED_4, X86_64_RELOC_SUBTRACTOR, X86_64_RELOC_UNSIGNED,
};

/// Whether an atom dependency may be encoded in the field's addend.
#[inline]
pub fn has_implicit_addend(arm64: bool, kind: u8) -> bool {
    if arm64 {
        matches!(kind, ARM64_RELOC_UNSIGNED | ARM64_RELOC_AUTHENTICATED_POINTER)
    } else {
        matches!(
            kind,
            X86_64_RELOC_UNSIGNED
                | X86_64_RELOC_SIGNED
                | X86_64_RELOC_SIGNED_1
                | X86_64_RELOC_SIGNED_2
                | X86_64_RELOC_SIGNED_4
                | X86_64_RELOC_BRANCH
        )
    }
}

/// The other string that an offset leads to from the address `from` in the
/// C string piece `own`. The input address `target` is the sum. Strings are
/// placed one by one, so they need not follow each other in the output.
///
/// A pointer past the end (`"abc" + 4`) is still the end of its own string,
/// as C has it, and so are places that no string of the section holds. The
/// end of the section belongs to its last string.
pub fn other_string(object: &MachoObject<'_>, own: InputSectionId, from: u64, target: u64) -> Option<InputSectionId> {
    let sections = &object.sections;
    let piece = &sections[own.index()];
    if piece.sect_type() != S_CSTRING_LITERALS || within_own_string(object, piece, from, target) {
        return None;
    }
    // The pieces of a section are next to each other, in the order of their
    // addresses.
    let section = piece.input_section;
    let before =
        |other: &MachoSection| other.input_section < section || other.input_section == section && other.addr <= target;
    let index = sections.partition_point(before).checked_sub(1)?;
    let other = &sections[index];
    if index == own.index() || other.input_section != section || target - other.addr > other.size {
        return None;
    }
    Some(InputSectionId::from_usize_unchecked(index))
}

/// Whether `target` is in `piece`, or at the end of the string that holds
/// `from`. A piece can have several strings, if none of them has a copy.
#[inline]
fn within_own_string(object: &MachoObject<'_>, piece: &MachoSection, from: u64, target: u64) -> bool {
    if target < piece.addr || target - piece.addr > piece.size {
        return false;
    }
    if target - piece.addr < piece.size {
        return true;
    }
    let bytes = object.section_bytes(piece);
    let rest = bytes.get(from.wrapping_sub(piece.addr) as usize..).unwrap_or(&[]);
    // A NUL before the last byte ends the string sooner.
    rest.iter().position(|&byte| byte == 0).is_none_or(|end| end + 1 == rest.len())
}

/// Relocation application maps local `symbol + addend` through the atom
/// containing that input address. Dead stripping must retain that atom too.
/// The symbol's own atom remains a dependency of the ordinary symbol edge.
#[inline(always)]
pub fn additional_target(
    object: &MachoObject<'_>,
    source: &MachoSection,
    index: usize,
    explicit: i64,
) -> Option<InputSectionId> {
    let arm64 = object.cputype == CPU_TYPE_ARM64;
    let relocation = source.relocs[index];
    if !relocation.is_extern() {
        return None;
    }
    let symbol_index = relocation.symbolnum() as usize;
    let symbol = object.symbols.get(symbol_index)?;
    // As `symbol_plus` resolves it: a global's offset is atom-relative on
    // x86_64 (as in ld64), and a weak global may resolve to another copy.
    if !symbol.is_defined_sect() || (symbol.is_ext() && (symbol.is_weak_def() || object.cputype == CPU_TYPE_X86_64)) {
        return None;
    }
    let offset = match (arm64, relocation.r_type()) {
        // ARMv7 carries such an offset only in an absolute pointer.
        _ if object.cputype == CPU_TYPE_ARM => {
            if relocation.r_type() != ARM_RELOC_VANILLA || relocation.pcrel() || relocation.field_width() != 4 {
                return None;
            }
            let at = usize::try_from(relocation.r_address).ok()?;
            i64::from(read_i32_le(object.section_bytes(source), at)?)
        }
        (true, ARM64_RELOC_PAGE21 | ARM64_RELOC_PAGEOFF12 | ARM64_RELOC_BRANCH26) => explicit,
        (true, ARM64_RELOC_AUTHENTICATED_POINTER) => {
            let at = usize::try_from(relocation.r_address).ok()?;
            explicit.wrapping_add(i64::from(read_i32_le(object.section_bytes(source), at)?))
        }
        (
            false,
            X86_64_RELOC_SIGNED
            | X86_64_RELOC_SIGNED_1
            | X86_64_RELOC_SIGNED_2
            | X86_64_RELOC_SIGNED_4
            | X86_64_RELOC_BRANCH,
        ) => {
            let extra = match relocation.r_type() {
                X86_64_RELOC_SIGNED_1 => 1,
                X86_64_RELOC_SIGNED_2 => 2,
                X86_64_RELOC_SIGNED_4 => 4,
                _ => 0,
            };
            let at = usize::try_from(relocation.r_address).ok()?;
            i64::from(read_i32_le(object.section_bytes(source), at)?) + extra
        }
        (true, ARM64_RELOC_UNSIGNED) | (false, X86_64_RELOC_UNSIGNED) => {
            // A subtractor's shared field combines two symbol addresses;
            // it is not a displacement from either symbol alone.
            let subtractor = if arm64 { ARM64_RELOC_SUBTRACTOR } else { X86_64_RELOC_SUBTRACTOR };
            if index > 0 && source.relocs[index - 1].r_type() == subtractor {
                return None;
            }
            let bytes = object.section_bytes(source);
            let at = usize::try_from(relocation.r_address).ok()?;
            let implicit = match relocation.field_width() {
                4 => i64::from(read_i32_le(bytes, at)?),
                8 => read_i64_le(bytes, at)?,
                _ => return None,
            };
            explicit.wrapping_add(implicit)
        }
        _ => return None,
    };
    if offset == 0 {
        return None;
    }
    let own = *object.sym_sect.get(symbol_index)?;
    object.sections.get(own.index())?;
    other_string(object, own, symbol.n_value, symbol.n_value.wrapping_add_signed(offset))
}

/// The input address a scattered ARMv7 relocation's field reaches, which
/// its `r_value` (the piece it is resolved through) need not hold: a C
/// string label plus an offset into a later string. Only an absolute
/// pointer holds it; a difference's field may add any constant (a PC bias)
/// that ld64, too, keeps relative to `r_value`'s piece.
#[inline]
pub fn arm_scattered_target(object: &MachoObject<'_>, source: &MachoSection, index: usize) -> Option<u32> {
    let relocation = source.relocs[index];
    if relocation.r_type() != ARM_RELOC_VANILLA || relocation.pcrel() || relocation.field_width() != 4 {
        return None;
    }
    read_u32_le(object.section_bytes(source), usize::try_from(relocation.r_address).ok()?)
}

/// How far a scattered ARMv7 relocation moves its field: as far as the
/// piece of its `r_value`, `from`, moved, unless `to`, the address the
/// field reaches, is in another C string, which can be placed apart.
/// `None` when `from` was not placed.
#[inline]
pub fn scattered_shift(
    object: &AtomLookup<'_>,
    lookup: impl Fn(u32) -> Option<u64>,
    from: u32,
    to: u32,
) -> Option<i64> {
    let moved = |value: u32, addr: u64| addr as i64 - i64::from(value);
    let own = moved(from, lookup(from)?);
    let start = u64::from(from);
    let other = (object.section_containing(start))
        .and_then(|piece| other_string(object, piece, start, u64::from(to)))
        .map(|piece| object.sections[piece.index()].addr as u32);
    Some(other.and_then(|start| Some(moved(start, lookup(start)?))).unwrap_or(own))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn atom(flags: u32) -> MachoSection {
        MachoSection {
            segname: bald_macho_section_name::SectionName::literal("__DATA"),
            sectname: bald_macho_section_name::SectionName::literal("__data"),
            addr: 0x100,
            size: 0x20,
            offset: 0,
            align_pow2: 3,
            flags,
            alignment_offset: 0,
            input_section: InputSectionId::from_usize_unchecked(0),
            relocs: Vec::new(),
            extras: None,
        }
    }

    /// Sections of data and of strings. The strings are cut at 5 and 13, so
    /// the second piece has two.
    fn object() -> MachoObject<'static> {
        let mut object = MachoObject::empty(CPU_TYPE_ARM64);
        object.data = b"abc\0\0one\0two\0last\0";
        let piece = |section, start: u64, end: u64, flags| MachoSection {
            addr: 0x100 + start,
            size: end - start,
            offset: start as u32,
            input_section: InputSectionId::from_usize_unchecked(section),
            ..atom(flags)
        };
        object.sections = vec![
            piece(0, 0, 18, 0),
            piece(1, 0, 4, S_CSTRING_LITERALS),
            piece(1, 4, 5, S_CSTRING_LITERALS),
            piece(1, 5, 13, S_CSTRING_LITERALS),
            piece(1, 13, 18, S_CSTRING_LITERALS),
            piece(2, 18, 30, 0),
        ];
        object
    }

    #[test]
    fn an_offset_leaves_its_string_only_past_the_end() {
        let object = object();
        let to = |own, from: u64, target: u64| {
            other_string(
                &object,
                InputSectionId::from_usize_unchecked(own),
                0x100 + from,
                0x100_u64.wrapping_add(target),
            )
            .map(|piece| piece.index())
        };
        // The end of a string is its own, and then the next ones follow.
        assert_eq!([to(1, 0, 3), to(1, 0, 4), to(1, 1, 4), to(1, 0, 5)], [None, None, None, Some(3)]);
        assert_eq!([to(2, 4, 5), to(2, 4, 3), to(2, 4, 4)], [None, Some(1), None]);
        // From "one", the end of "two" is the start of "last".
        assert_eq!([to(3, 5, 9), to(3, 5, 13), to(3, 9, 13), to(3, 11, 13)], [None, Some(4), None, None]);
        // The section's end is that of the last string. Nothing lies beyond.
        assert_eq!(
            [to(1, 0, 18), to(4, 13, 18), to(1, 0, 19), to(1, 0, 0_u64.wrapping_sub(1))],
            [Some(4), None, None, None]
        );
        assert_eq!([to(0, 0, 4), to(0, 0, 18), to(0, 0, 20)], [None, None, None]);
    }
}
