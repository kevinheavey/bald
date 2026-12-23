//! Preserve the aggregate strength of imported symbols across object edits.
use bald_macho_input::MachoObject;
use bald_macho_types::{N_WEAK_REF, SectionKind};
use rustc_hash::FxHashSet;

/// Collect names in one symbol pass; only weak declarations need a second list.
pub fn references<const SORT: bool>(
    object: &MachoObject,
    mut name: impl FnMut(usize) -> Option<String>,
) -> (Vec<String>, Vec<String>) {
    let strong_names = std::cell::OnceCell::new();
    let mut refs = Vec::new();
    let mut weak_refs = Vec::new();
    for (index, symbol) in object.symbols.iter().enumerate() {
        if symbol.is_stab() || !symbol.is_ext() || symbol.is_defined_sect() {
            continue;
        }
        if let Some(name) = name(index) {
            if symbol.is_undef() && symbol.n_desc & N_WEAK_REF != 0 {
                // Duplicate undefined nlists may disagree: any strong
                // declaration wins, just as in the full resolver.
                let strong = strong_names.get_or_init(|| {
                    object
                        .symbols
                        .iter()
                        .filter(|s| !s.is_stab() && s.is_ext() && s.is_undef() && s.n_desc & N_WEAK_REF == 0)
                        .map(|s| object.sym_name(s))
                        .collect::<FxHashSet<_>>()
                });
                if !strong.contains(object.sym_name(symbol)) {
                    weak_refs.push(name.clone());
                }
            }
            refs.push(name);
        }
    }
    if SORT {
        refs.sort_unstable();
        refs.dedup();
    }
    weak_refs.sort_unstable();
    weak_refs.dedup();
    (refs, weak_refs)
}

/// External symbol indices named by relocations in retained atoms.
fn live_symbols(object: &MachoObject, mut live: impl FnMut(usize) -> bool) -> FxHashSet<usize> {
    object
        .sections
        .iter()
        .enumerate()
        .filter(|(index, _)| live(*index))
        .flat_map(|(_, section)| section.relocs.iter())
        .filter(|relocation| relocation.is_extern())
        .map(|relocation| relocation.symbolnum() as usize)
        .collect()
}

/// Resolve providers before reachability, then retain only live import users.
pub fn retain_live(
    imports: &mut bald_macho_core::Imports,
    objects: &[MachoObject],
    names: &bald_macho_names::NameTable,
    object_names: &bald_macho_names::ObjectNames,
    live: &[Vec<bool>],
    required: impl Fn(&str) -> bool,
) {
    let used: FxHashSet<_> = objects
        .iter()
        .enumerate()
        .flat_map(|(object, input)| {
            live_symbols(input, |section| live[object][section]).into_iter().map(move |symbol| {
                object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(object, symbol))
            })
        })
        .collect();
    imports.names.retain(|name| used.contains(name) || std::str::from_utf8(names.get(*name)).is_ok_and(&required));
}

/// The names of `refs` that only atoms the link left out refer to, without
/// `-dead_strip`: weak copies that lost. Unwind information is not placed
/// itself, and what it names is in use.
pub fn dropped_references<'a>(
    object: &MachoObject,
    refs: &[String],
    mut placed: impl FnMut(usize) -> bool,
    name: impl Fn(usize) -> &'a [u8],
) -> Vec<String> {
    let mut left_out = vec![false; object.sections.len()];
    for (index, section) in object.sections.iter().enumerate() {
        left_out[index] = !section.relocs.is_empty()
            && section.flags & bald_macho_types::S_ATTR_DEBUG == 0
            && !section.is_section(SectionKind::CompactUnwind)
            && !section.is_section(SectionKind::EhFrame)
            && !placed(index);
    }
    if refs.is_empty() || !left_out.contains(&true) {
        return Vec::new();
    }
    let mut dropped: FxHashSet<&[u8]> = live_symbols(object, |index| left_out[index]).into_iter().map(&name).collect();
    let refs: FxHashSet<&[u8]> = refs.iter().map(|name| name.as_bytes()).collect();
    dropped.retain(|name| refs.contains(name));
    let kept = object.sections.iter().zip(&left_out).filter(|(_, left_out)| !**left_out);
    for relocation in kept.flat_map(|(section, _)| section.relocs.iter()).filter(|relocation| relocation.is_extern()) {
        if dropped.is_empty() {
            break;
        }
        dropped.remove(name(relocation.symbolnum() as usize));
    }
    let mut dropped: Vec<_> = dropped.into_iter().map(bald_macho_names::lossy_string).collect();
    dropped.sort_unstable();
    dropped
}

/// Keep declaration strength independent of relocation reachability.
pub fn dead_references<'a>(
    object: &MachoObject,
    refs: &[String],
    mut live: impl FnMut(usize) -> bool,
    name: impl Fn(usize) -> &'a [u8],
) -> Vec<String> {
    if refs.is_empty() {
        return Vec::new();
    }
    let mut unused: FxHashSet<&[u8]> = refs.iter().map(|name| name.as_bytes()).collect();
    for (index, section) in object.sections.iter().enumerate() {
        if !live(index) {
            continue;
        }
        for relocation in section.relocs.iter().filter(|relocation| relocation.is_extern()) {
            unused.remove(name(relocation.symbolnum() as usize));
            if unused.is_empty() {
                return Vec::new();
            }
        }
    }
    let mut dead: Vec<_> = unused.into_iter().map(bald_macho_names::lossy_string).collect();
    dead.sort_unstable();
    dead.dedup();
    dead
}
