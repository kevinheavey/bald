#![forbid(unsafe_code)]
//! The trap stubs that stand in for missing Wasm functions (see
//! bald-wasm-imports).

use bald_wasm_object::object::{Object, Stub};
use bald_wasm_values::reachable::Reachable;
use hashbrown::{HashMap, HashSet};

/// Like wasm-ld, gives each missing function one stub, standing for all
/// its references (bald-wasm-memory-values gives the rest its value), and
/// weak only when its symbol is; missing strong functions of one signature
/// share a stub. Every stub's address is null, as
/// `--unresolved-symbols=ignore-all` promises: wasm-ld instead gives a strong
/// stub a table slot when the first live relocation it scans against the
/// symbol takes its address (LLD #60806).
pub fn order_stubs<'a>(
    objects: &[Object<'a>],
    live_code: &Reachable,
    live_data: &Reachable,
    function_index: impl Fn((usize, usize)) -> bool,
    references: Vec<((usize, usize), u32, bool)>,
) -> Stubs<'a> {
    let symbol = |r: (usize, usize)| &objects[r.0].symbols[r.1];
    let live_chunks = |oi: usize| {
        let object = &objects[oi];
        let code = (0..object.code.len()).filter(move |&ci| live_code.contains(&(oi, ci))).map(|ci| &object.code[ci]);
        let data = (0..object.data.len()).filter(move |&di| live_data.contains(&(oi, di))).map(|di| &object.data[di]);
        code.chain(data)
    };
    // wasm-ld collects a weak stub unless a live relocation other than a
    // table index, which only takes its (null) address, reaches it.
    let weak_names: HashSet<&str> =
        (references.iter()).filter(|&&(_, _, weak)| weak).map(|&(r, _, _)| symbol(r).name).collect();
    let mut called = HashSet::new();
    for (oi, object) in objects.iter().enumerate() {
        if weak_names.is_empty() {
            break;
        }
        // An object may define a missing name itself: with --wrap=f its calls
        // to its own __real_f go to f, which may be missing.
        let referring: HashSet<usize> = (object.symbols.iter().enumerate())
            .filter(|(_, s)| s.kind == 0 && !s.local() && weak_names.contains(s.name))
            .map(|(i, _)| i)
            .collect();
        if referring.is_empty() {
            continue;
        }
        for chunk in live_chunks(oi) {
            for rel in object.relocs(chunk) {
                if !matches!(rel.kind, 1 | 2 | 6 | 18 | 19) && referring.contains(&rel.index()) {
                    called.insert(object.symbols[rel.index()].name);
                }
            }
        }
    }
    let strong: HashSet<&str> =
        references.iter().filter(|(r, _, _)| !symbol(*r).weak()).map(|(r, _, _)| symbol(*r).name).collect();
    let mut seen = HashSet::new();
    let kept = references.into_iter().filter(|&(r, _, weak)| {
        let s = symbol(r);
        (!s.weak() || !strong.contains(s.name))
            && (!weak || called.contains(s.name) || function_index(r))
            && seen.insert(s.name)
    });
    // wasm-ld makes the weak stubs while resolving symbols, then one
    // undefined_stub per signature while scanning relocations.
    let (weak, strong): (Vec<_>, Vec<_>) = kept.partition(|&(_, _, weak)| weak);
    let mut stubs: Vec<Stub> = weak.into_iter().map(|(symbol, ty, weak)| Stub { symbol, ty, weak }).collect();
    let mut by_type = HashMap::new();
    let mut aliases = Vec::new();
    for (r, ty, weak) in strong {
        match by_type.entry(ty) {
            hashbrown::hash_map::Entry::Occupied(shared) => aliases.push((symbol(r).name, *shared.get())),
            hashbrown::hash_map::Entry::Vacant(slot) => {
                slot.insert(stubs.len() as u32);
                stubs.push(Stub { symbol: r, ty, weak });
            }
        }
    }
    Stubs { stubs, aliases }
}

/// The stub functions, and the names of missing functions that share
/// another's stub with the position of that stub.
pub struct Stubs<'a> {
    pub stubs: Vec<Stub>,
    pub aliases: Vec<(&'a str, u32)>,
}
