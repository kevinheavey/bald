//! MinGW groups the ARM64EC thunks in an object by section suffix. Each
//! thunk has its own COMDAT key, but the group shares one unwind table.
use crate::Comdat;
use bald_coff::CoffObject;
use bald_pe_write_types::InputSectionRef;
use rustc_hash::FxHashSet;

pub(super) fn suffixes<'a>(object: &'a CoffObject<'_>, sections: impl Iterator<Item = usize>) -> FxHashSet<&'a [u8]> {
    sections.filter_map(|i| object.section_name_at(i).strip_prefix(b".wowthk$")).collect()
}

/// The suffix that names the group of a [`Comdat::ThunkUnwind`] section.
fn own_suffix<'a>(object: &'a CoffObject<'_>, section: usize) -> Option<&'a [u8]> {
    let name = object.section_name_at(section);
    name.strip_prefix(b".pdata$").or_else(|| name.strip_prefix(b".xdata$"))
}

/// Only a group with at least one prevailing thunk contributes a table.
/// An object with nothing but losing copies must not add empty records.
pub fn select_unwind(object: &CoffObject<'_>, roles: &[Option<Comdat>], kept: &mut [bool]) {
    let mut groups = None;
    for (i, role) in roles.iter().enumerate() {
        if !matches!(role, Some(Comdat::ThunkUnwind)) {
            continue;
        }
        let groups = groups.get_or_insert_with(|| suffixes(object, (0..kept.len()).filter(|&j| kept[j])));
        kept[i] = own_suffix(object, i).is_some_and(|suffix| groups.contains(suffix));
    }
}

/// Reverse the local .pdata -> .wowthk edges for GC. Any live thunk keeps
/// the table and through it the object's .xdata, even when the last thunk
/// lost COMDAT selection or isn't otherwise reachable.
pub fn add_unwind_edges(
    objects: &[CoffObject<'_>],
    roles: &[Vec<Option<Comdat>>],
    kept: &[Vec<bool>],
    edges: &mut Vec<(Option<InputSectionRef>, InputSectionRef)>,
) {
    for (oi, object) in objects.iter().enumerate() {
        if !bald_coff_types::is_arm64ec(object.header.machine) {
            continue;
        }
        for (si, role) in roles[oi].iter().enumerate() {
            if !matches!(role, Some(Comdat::ThunkUnwind)) {
                continue;
            }
            if !kept[oi][si] || !object.section_name_at(si).starts_with(b".pdata$") {
                continue;
            }
            let table = InputSectionRef::from_indices_unchecked(oi, si);
            for reloc in object.relocs(si) {
                let Some(symbol) = object.symbols.get(reloc.symbol.index()) else { continue };
                let target = symbol.section_number.wrapping_sub(1) as usize;
                if kept[oi].get(target) == Some(&true)
                    && object.section_name_at(target).strip_prefix(b".wowthk$") == own_suffix(object, si)
                {
                    edges.push((Some(InputSectionRef::from_indices_unchecked(oi, target)), table));
                }
            }
        }
    }
}
