//! Function imports share the symbol table's insertion order, whether the
//! symbol is undefined, preemptible, or supplied by generated LTO code.
use bald_wasm_object::object::{Import, Object};
use bald_wasm_options::Options;
use hashbrown::HashMap;

pub fn reorder<'a>(
    opts: &Options,
    objects: &[Object<'a>],
    active: &[bool],
    names: &crate::ImportNames<'a>,
    imports: &mut Vec<(Import<'a>, u32)>,
    live: &[(usize, usize)],
) -> Option<Vec<u32>> {
    if imports.len() < 2 || !(opts.shared() || objects.iter().any(|object| !object.symbol_ranks.is_empty())) {
        return None;
    }
    // Only keys that name an import matter. Indexing their slots keeps the
    // per-symbol probe in a table the size of the import list, not of every
    // undefined reference in the link.
    let mut slots = HashMap::with_capacity(imports.len());
    for (import, _) in imports.iter() {
        let next = slots.len();
        slots.entry((import.module, import.name)).or_insert(next);
    }
    let key = |object: &Object<'a>, symbol: &bald_wasm_object::object::Symbol<'a>| {
        if symbol.kind != 0 || symbol.local() {
            None
        } else if symbol.undefined() {
            let import = object.imports.get(symbol.index as usize)?;
            let import = bald_wasm_wrap::wrap::import_spelling(opts, crate::spelling(names, symbol.name, import));
            slots.get(&(import.module, import.name)).copied()
        } else if symbol.weak() && symbol.flags & 4 == 0 {
            slots.get(&("env", bald_wasm_wrap::wrap::output_name(opts, symbol.name))).copied()
        } else {
            None
        }
    };
    // wasm-ld imports a function at its symbol's place in the table, and
    // only for a live symbol: another name that shares the import (a Rust
    // `extern` block and wasi-libc both naming `environ_get`) but that GC
    // dropped does not move it.
    let live_names: hashbrown::HashSet<&str> = (live.iter())
        .filter_map(|&(oi, si)| {
            let symbol = &objects[oi].symbols[si];
            key(&objects[oi], symbol).map(|_| symbol.name)
        })
        .collect();
    let mut ranks = vec![None; slots.len()];
    for (oi, object) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
        for (si, symbol) in object.symbols.iter().enumerate() {
            let Some(slot) = key(object, symbol) else { continue };
            if !live_names.contains(symbol.name) {
                continue;
            }
            let rank = object.symbol_rank(oi, si);
            let old: &mut Option<(usize, usize)> = &mut ranks[slot];
            *old = Some(old.map_or(rank, |old| std::cmp::min(old, rank)));
        }
    }
    let rank = |index: usize| {
        let import = &imports[index].0;
        ranks[slots[&(import.module, import.name)]].unwrap_or((usize::MAX, index))
    };
    if (0..imports.len()).is_sorted_by_key(&rank) {
        return None;
    }
    let mut order: Vec<_> = (0..imports.len()).collect();
    order.sort_by_cached_key(|&index| rank(index));
    let mut map = vec![0; imports.len()];
    for (new, &old) in order.iter().enumerate() {
        map[old] = new as u32;
    }
    *imports = order.into_iter().map(|old| imports[old].clone()).collect();
    Some(map)
}
