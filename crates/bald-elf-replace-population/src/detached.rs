//! Leave an unchanged standalone function alone when neither revision has
//! an external reference, competing definition, or command-line root for it.
use bald_elf_replace::Changed;
use bald_elf_replace_inputs::Shelf;
use bald_input_name::name_key;
use bald_input_types::GsymMeta;
use rustc_hash::{FxHashMap, FxHashSet};

pub(super) fn objects<'a>(
    shelf: &'a Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    required: &FxHashSet<Vec<u8>>,
) -> FxHashMap<&'a str, (u32, u64, u64)> {
    let mut candidates = FxHashMap::default();
    for (&key, entry) in &shelf.loaded.index {
        if let [meta] = entry.meta()
            && meta.flags & GsymMeta::STANDALONE_FUNCTION != 0
            && entry.sig().is_empty()
            && let Ok(key) = std::str::from_utf8(key)
            && shelf.order.contains_key(key)
        {
            candidates.insert(key, (meta.len, meta.h, meta.c));
        }
    }
    if candidates.is_empty() {
        return FxHashMap::default();
    }
    let mut counts: FxHashMap<_, u8> = candidates.values().map(|&key| (key, 0)).collect();
    // A hash collision adds a possible use and keeps the input on the scan.
    for entry in shelf.loaded.index.values() {
        if entry.first_global.checked_add(entry.meta().len() as u32) != Some(entry.nsyms)
            || !entry.tables_intact(shelf.loaded.key_check)
        {
            return FxHashMap::default();
        }
        for m in entry.meta().iter().chain(entry.sig()) {
            if let Some(count) = counts.get_mut(&(m.len, m.h, m.c)) {
                *count = count.saturating_add(1);
            }
        }
    }
    let mut referenced = |name: &[u8]| {
        if let Some(count) = counts.get_mut(&name_key(shelf.keys, name)) {
            *count = 2;
        }
    };
    for root in required.iter().map(Vec::as_slice).chain([b"_init".as_slice(), b"_fini"]) {
        referenced(root);
    }
    // Cold metadata, the last committed state, and the edited files each
    // contribute names. The file itself must still have its cold contents.
    for o in shelf.state.into_iter().flat_map(|s| &s.objects) {
        candidates.remove(o.key.as_str());
        for name in o.names.iter().map(|n| &n.name).chain(&o.spare).chain(&o.undefined).chain(&o.used) {
            referenced(name);
        }
    }
    for c in changed {
        candidates.remove(c.key.as_str());
        for (i, sym) in c.object.symbols.iter().enumerate() {
            if sym.binding() != bald_elf_types::STB_LOCAL {
                referenced(c.object.symbol_name(i));
            }
        }
    }
    candidates.retain(|_, key| counts.get(key) == Some(&1));
    candidates
}
