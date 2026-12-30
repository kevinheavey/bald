//! `/ORDER:@file`: lay COMDAT functions out in the order a file lists them.
use super::{CoffObject, Contribution, InputSectionRef};
use bald_coff_types::{IMAGE_COMDAT_SELECT_ASSOCIATIVE, IMAGE_SCN_LNK_COMDAT, IMAGE_SYM_CLASS_STATIC};
use rustc_hash::{FxHashMap, FxHashSet};

/// Each COMDAT section's leader: the symbol after its section definition
/// that names the section, which lld-link and link.exe order by. A section
/// that goes with another has none, whatever symbols it defines.
fn comdat_leaders<'a>(object: &'a CoffObject<'a>) -> Vec<(usize, &'a [u8])> {
    let mut leaders = Vec::new();
    let mut seen = FxHashSet::default();
    for (index, symbol) in object.symbols.iter().enumerate() {
        let Some(section) = usize::try_from(symbol.section_number).ok().and_then(|number| number.checked_sub(1)) else {
            continue;
        };
        let Some(header) = object.sections.get(section) else {
            continue;
        };
        let definition = symbol.storage_class == IMAGE_SYM_CLASS_STATIC && symbol.aux_count > 0;
        if definition
            && symbol.value == 0
            && symbol.sym_type == 0
            && object.first_aux_record(index).and_then(|aux| aux.get(14)) == Some(&IMAGE_COMDAT_SELECT_ASSOCIATIVE)
        {
            seen.insert(section);
        }
        if header.characteristics & IMAGE_SCN_LNK_COMDAT == 0 || definition || seen.contains(&section) {
            continue;
        }
        let name = object.symbol_name_at(bald_coff_types::SymbolId::from_u32(index as u32));
        if !name.is_empty() {
            seen.insert(section);
            leaders.push((section, name));
        }
    }
    leaders
}

/// `/ORDER` names that lead no COMDAT section, which lld-link warns about,
/// spelled as looked up: i386 C names with their `_` prefix.
pub fn missing_order_symbols(
    objects: &[CoffObject<'_>],
    order: &[bstr::BString],
    i386: bool,
    mingw: bool,
) -> Vec<bstr::BString> {
    if order.is_empty() {
        return Vec::new();
    }
    let leaders: rustc_hash::FxHashSet<&[u8]> = objects.iter().flat_map(comdat_leaders).map(|(_, name)| name).collect();
    order
        .iter()
        .map(|name| {
            if i386 && !bald_pe_write_types::lld_decorated(name.as_slice(), mingw) {
                bstr::BString::from([b"_".as_slice(), name.as_slice()].concat())
            } else {
                name.clone()
            }
        })
        .filter(|name| !leaders.contains(name.as_slice()))
        .collect()
}

/// Within each run of one output section and one input section name, put
/// the listed leaders first, in list order; the rest keep their order.
pub(super) fn apply(objects: &[CoffObject<'_>], contributions: &mut [Contribution], order: &[bstr::BString]) {
    let leaders: Vec<Vec<(usize, &[u8])>> = objects.iter().map(comdat_leaders).collect();
    let known: FxHashSet<&[u8]> = leaders.iter().flatten().map(|&(_, name)| name).collect();
    // As lld-link: each line naming a leader ranks it by how many names were
    // ranked before, so a repeated name takes its last line's place and may
    // tie a later name (ties keep input order). Missing names take no place.
    let mut priority: FxHashMap<&[u8], usize> = FxHashMap::default();
    for name in order.iter().map(|name| name.as_slice()).filter(|name| known.contains(name)) {
        let rank = priority.len();
        priority.insert(name, rank);
    }
    let mut ranks: FxHashMap<InputSectionRef, usize> = FxHashMap::default();
    for (oi, object_leaders) in leaders.iter().enumerate() {
        for &(si, name) in object_leaders {
            if let Some(&rank) = priority.get(name) {
                ranks.insert(InputSectionRef::from_indices_unchecked(oi, si), rank);
            }
        }
    }
    if ranks.is_empty() {
        return;
    }
    let name = |input: InputSectionRef| objects[input.object().index()].section_name_at(input.section().index());
    super::rank_within_names(contributions, name, |input| ranks.get(&input).copied().unwrap_or(usize::MAX));
}
