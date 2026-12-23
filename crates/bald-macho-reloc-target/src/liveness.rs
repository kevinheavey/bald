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

/// Whether `symbol + addend`, the input address `target`, stays in the
/// symbol's own atom `section`, its end included: a past-the-end pointer
/// (`&array[N]`) is the end of its array, as ld64 and ld64.lld resolve it,
/// not the start of whatever follows, which may be placed elsewhere. C
/// string pieces are cut finer than the assembler's atoms, so there a
/// label's base symbol plus an offset reaching the end names the next one.
#[inline]
pub fn within_own_atom(section: &MachoSection, target: u64) -> bool {
    target >= section.addr
        && (target - section.addr < section.size
            || (target - section.addr == section.size && section.sect_type() != S_CSTRING_LITERALS))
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
    let original = *object.sym_sect.get(symbol_index)?;
    let section = object.sections.get(original.index())?;
    if section.sect_type() != S_CSTRING_LITERALS {
        return None;
    }
    let target = symbol.n_value.wrapping_add_signed(offset);
    if within_own_atom(section, target) {
        return None;
    }
    let contains = |atom: &MachoSection| target >= atom.addr && target - atom.addr < atom.size;
    // This exceptional path can reach an earlier or a later literal. Do
    // not interpret a negative displacement as an unsigned forward offset.
    let same_section = |atom: &&MachoSection| atom.input_section == section.input_section;
    let index = if target < section.addr {
        object.sections[..original.index()]
            .iter()
            .rev()
            .take_while(same_section)
            .position(contains)
            .map(|distance| original.index() - distance - 1)
    } else {
        object.sections[original.index() + 1..]
            .iter()
            .take_while(same_section)
            .position(contains)
            .map(|distance| original.index() + distance + 1)
    }?;
    Some(InputSectionId::from_usize_unchecked(index))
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

/// The C string `to` lies in when it is past `piece`, the one holding the
/// address a scattered relocation names: as for a label plus an offset
/// (`within_own_atom`), that later string is the target.
#[inline]
pub fn crossed_cstring(object: &AtomLookup<'_>, piece: &MachoSection, to: u32) -> Option<InputSectionId> {
    if piece.sect_type() != S_CSTRING_LITERALS || within_own_atom(piece, u64::from(to)) {
        return None;
    }
    object.section_containing(u64::from(to))
}

/// How far a scattered ARMv7 relocation moves its field: as far as the
/// piece of its `r_value`, `from`, moved, unless `to`, the address the
/// field reaches, is in a later C string (see `crossed_cstring`), which can
/// be placed apart. `None` when `from` was not placed.
#[inline]
pub fn scattered_shift(
    object: &AtomLookup<'_>,
    lookup: impl Fn(u32) -> Option<u64>,
    from: u32,
    to: u32,
) -> Option<i64> {
    let moved = |value: u32, addr: u64| addr as i64 - i64::from(value);
    let own = moved(from, lookup(from)?);
    // Only a piece that moved differently needs the section search.
    Some(match lookup(to).map(|addr| moved(to, addr)) {
        Some(other)
            if other != own
                && object
                    .section_containing(u64::from(from))
                    .is_some_and(|piece| crossed_cstring(object, &object.sections[piece.index()], to).is_some()) =>
        {
            other
        }
        _ => own,
    })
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

    #[test]
    fn past_the_end_stays_in_its_atom_except_for_string_pieces() {
        let data = atom(0);
        assert!(within_own_atom(&data, 0x100));
        assert!(within_own_atom(&data, 0x120));
        assert!(!within_own_atom(&data, 0x121));
        assert!(!within_own_atom(&data, 0xff));
        let strings = atom(S_CSTRING_LITERALS);
        assert!(within_own_atom(&strings, 0x11f));
        assert!(!within_own_atom(&strings, 0x120));
    }
}
