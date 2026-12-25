//! Weak definitions of one name in several inputs, of which the link keeps the one that it loads first.
use super::Key;
use bald_elf_replace::Changed;
use bald_elf_replace_inputs::Shelf;
use bald_elf_types::STB_LOCAL;
use bald_input_cache_format::EntryView;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::FxHashSet;

const WEAK: u32 = 1 << 19;
const DEFINED: u32 = 1 << 20;

/// The hashes of the names that an input that is loaded when asked (`!named`) defines weakly and another input too, and
/// none strongly. The copies of a COMDAT group are alike, whichever is kept, but not one outside of the group.
pub(super) fn contested(
    par: &bald_par::Par,
    recorded: &[(&&[u8], &EntryView<'_>)],
    named: impl Fn(&[u8]) -> bool + Sync,
) -> FxHashSet<u64> {
    let key = |m: &GsymMeta| -> Key { (m.len, m.h, m.c) };
    let loose = |m: &&GsymMeta| m.flags & (WEAK | DEFINED | GsymMeta::GROUPED_DEFINITION) == WEAK | DEFINED;
    // Most links have no such input, which a look at the flags tells.
    let weak = |entry: &EntryView<'_>| entry.meta().iter().any(|m| m.flags & (WEAK | DEFINED) == WEAK | DEFINED);
    if !par.iter(recorded).any(|(path, entry)| weak(entry) && !named(path)) {
        return FxHashSet::default();
    }
    let loose: FxHashSet<Key> =
        par.iter(recorded).flat_map_iter(|(_, entry)| entry.meta().iter().filter(loose).map(key)).collect();
    if loose.is_empty() {
        return FxHashSet::default();
    }
    let mut copies: Vec<(Key, bool, bool)> = (par.iter(recorded))
        .flat_map_iter(|(path, entry)| {
            let asked = std::cell::LazyCell::new(|| !named(path));
            let defines = entry.meta().iter().filter(|m| m.flags & DEFINED != 0 && loose.contains(&key(m)));
            defines.map(move |m| (key(m), m.flags & WEAK == 0, *asked))
        })
        .collect();
    copies.sort_unstable();
    let open = |of: &[(Key, bool, bool)]| of.len() > 1 && of.iter().any(|c| c.2) && !of.iter().any(|c| c.1);
    copies.chunk_by(|a, b| a.0 == b.0).filter(|of| open(of)).map(|of| of[0].0.2).collect()
}

/// Take from `names`, name hashes, those that a loose object ahead of every archive defines after the edit. The first of
/// these objects gives a weak name its definition, in whatever order the link loads members.
pub(super) fn drop_defined_ahead(shelf: &Shelf<'_, '_, '_>, changed: &[Changed<'_>], names: &mut FxHashSet<u64>) {
    let first = bald_elf_replace_demand::archive::first_other();
    let ahead = |key: &str| shelf.order.get(key).is_some_and(|&at| at < first);
    let hash = |name: &[u8]| bald_input_name::name_confirm(shelf.keys, name);
    // An object's latest contents count: the edit's, else those that a patch placed, else the full link's.
    let mut newer: FxHashSet<&str> = FxHashSet::default();
    for c in changed {
        newer.insert(&c.key);
        if ahead(&c.key) {
            let globals = c.object.symbols.iter().enumerate();
            let defined = globals.filter(|(_, symbol)| symbol.binding() != STB_LOCAL && symbol.in_section());
            for (i, _) in defined {
                names.remove(&hash(c.object.symbol_name(i)));
            }
        }
    }
    for object in shelf.state.iter().flat_map(|state| &state.objects) {
        if newer.insert(&object.key) && ahead(&object.key) {
            let defined = object.names.iter().map(|name| &name.name).chain(&object.spare);
            for name in defined {
                names.remove(&hash(name));
            }
        }
    }
    for (key, entry) in &shelf.loaded.index {
        if names.is_empty() {
            return;
        }
        let Some(key) = std::str::from_utf8(key).ok().filter(|key| key.ends_with(".o")) else { continue };
        let key = bald_elf_replace_old::stable(key);
        if ahead(&key) && !newer.contains(key.as_str()) {
            for m in entry.meta().iter().filter(|m| m.flags & (1 << 20) != 0) {
                names.remove(&m.c);
            }
        }
    }
}
