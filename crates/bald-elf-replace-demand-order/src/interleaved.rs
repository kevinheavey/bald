//! A later direct definition wins binding, but GNU may already have pulled
//! a member for an earlier demand. The member can bring retained data.
use super::Key;
use bald_elf_replace::Changed;
use bald_elf_replace_inputs::Shelf;
use bald_input_name::name_key;
use rustc_hash::FxHashMap;

pub(super) fn check(
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    demands: &FxHashMap<Key, usize>,
) -> Result<(), String> {
    if demands.is_empty() {
        return Ok(());
    }
    let last = shelf.order.values().copied().max().unwrap_or(0);
    let possible = shelf.loaded.index.iter().any(|(&path, entry)| {
        entry.nsyms == 0 && std::str::from_utf8(path).ok().and_then(|p| shelf.order.get(p)).is_some_and(|&at| at < last)
    });
    if !possible {
        return Ok(());
    }
    let mut spans = FxHashMap::default();
    let mut definition = |key: Key, at: usize| {
        if let Some(&first) = demands.get(&key)
            && first < at
        {
            let span = spans.entry(key).or_insert((first, at));
            span.1 = span.1.max(at);
        }
    };
    for (&path, entry) in &shelf.loaded.index {
        if let Some(&at) = std::str::from_utf8(path).ok().and_then(|p| shelf.order.get(p)) {
            for m in entry.meta().iter().filter(|m| m.flags & (1 << 20) != 0) {
                definition((m.len, m.h, m.c), at);
            }
        }
    }
    for o in shelf.state.into_iter().flat_map(|s| &s.objects) {
        if let Some(&at) = shelf.order.get(&o.key) {
            for n in o.names.iter().map(|n| &n.name).chain(&o.spare) {
                definition(name_key(shelf.keys, n), at);
            }
        }
    }
    for c in changed {
        if let Some(&at) = shelf.order.get(&c.key) {
            for (i, symbol) in c.object.symbols.iter().enumerate() {
                if symbol.in_section() && symbol.binding() != bald_elf_types::STB_LOCAL {
                    definition(name_key(shelf.keys, c.object.symbol_name(i)), at);
                }
            }
        }
    }
    if spans.is_empty() {
        return Ok(());
    }
    for (path, &at) in shelf.order {
        if !spans.values().any(|&(first, last)| first < at && at < last) {
            continue;
        }
        if shelf.loaded.index.get(path.as_bytes()).is_some_and(|entry| entry.nsyms != 0) {
            continue;
        }
        let bytes = shelf
            .others
            .changes
            .files
            .iter()
            .find(|f| &f.cache_path == path)
            .map(|f| f.data)
            .or_else(|| shelf.others.mapped(path).1)
            .ok_or("an intervening archive is unreadable")?;
        if !bytes.starts_with(bald_ar::ARCHIVE_MAGIC) {
            continue;
        }
        let mut symbols = bald_ar::gnu_symbols(bytes).ok_or("an intervening archive has no readable GNU index")?;
        if symbols.any(|(name, _)| {
            spans.get(&name_key(shelf.keys, name)).is_some_and(|&(first, last)| first < at && at < last)
        }) {
            return Err("an earlier archive may be extracted before the winning direct definition".into());
        }
    }
    Ok(())
}
