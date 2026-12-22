//! Function imports share the symbol table's insertion order, whether the
//! symbol is undefined, preemptible, or supplied by generated LTO code.
use bald_wasm_object::object::{Import, Object};
use bald_wasm_options::Options;
use hashbrown::HashMap;

/// Sorts `imports` after the first `fixed`, which the linker itself adds.
#[allow(clippy::too_many_arguments)]
pub fn reorder<'a>(
    opts: &Options,
    objects: &[Object<'a>],
    active: &[bool],
    names: &crate::ImportNames<'a>,
    imports: &mut Vec<(Import<'a>, u32)>,
    live: &[(usize, usize)],
    fixed: usize,
    imported: impl Fn((usize, usize)) -> bool,
) -> Option<Vec<u32>> {
    // Without garbage collection every declaration is live, so the imports are
    // already in order; a collected one may name a live import first.
    let unordered = opts.module.gc.enabled() || opts.shared();
    if imports.len() < 2 || !(unordered || objects.iter().any(|object| !object.symbol_ranks.is_empty())) {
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
    let mut live_names = HashMap::<&str, usize>::new();
    for &(oi, si) in live {
        let symbol = &objects[oi].symbols[si];
        if symbol.kind == 0
            && (!symbol.undefined() || imported((oi, si)))
            && !live_names.contains_key(symbol.name)
            && let Some(slot) = key(&objects[oi], symbol)
        {
            live_names.insert(symbol.name, slot);
        }
    }
    // Few of a link's symbols name an import, so tell most of the others
    // apart by a few bytes, without hashing their names.
    let shape = |name: &str| {
        let byte = |b: Option<&u8>| usize::from(b.copied().unwrap_or_default());
        let mut bytes = name.as_bytes().iter();
        let (last, first) = (byte(bytes.next_back()), byte(bytes.next()));
        let bit = (name.len() ^ (last << 3) ^ (first << 6) ^ (byte(bytes.next_back()) << 5)) & 4095;
        (bit / 64, 1u64 << (bit % 64))
    };
    let mut shapes = [0u64; 64];
    for name in live_names.keys() {
        let (word, bit) = shape(name);
        shapes[word] |= bit;
    }
    let mut ranks = vec![None; slots.len()];
    for (oi, object) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
        for (si, symbol) in object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.kind == 0) {
            let (word, bit) = shape(symbol.name);
            if shapes[word] & bit == 0 || symbol.local() || !(symbol.undefined() || symbol.weak()) {
                continue;
            }
            // A hidden or strong definition takes no import.
            if !symbol.undefined() && symbol.flags & 4 != 0 {
                continue;
            }
            let Some(&slot) = live_names.get(symbol.name) else { continue };
            let rank = object.symbol_rank(oi, si);
            let old: &mut Option<(usize, usize)> = &mut ranks[slot];
            *old = Some(old.map_or(rank, |old| std::cmp::min(old, rank)));
        }
    }
    let rank = |index: usize| {
        let import = &imports[index].0;
        let rank = || ranks[slots[&(import.module, import.name)]].unwrap_or((usize::MAX, index));
        (index >= fixed).then(rank)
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
