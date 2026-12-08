#![forbid(unsafe_code)]
//! The trap stubs that stand in for missing Wasm functions (see
//! bald-wasm-imports).

use bald_wasm_object::object::{Object, Stub};
use bald_wasm_values::reachable::Reachable;
use hashbrown::HashSet;

/// Like wasm-ld, gives each missing function one stub, standing for all
/// its references (bald-wasm-memory-values gives the rest its value), and
/// weak only when its symbol is. Every stub's address is null, as
/// `--unresolved-symbols=ignore-all` promises: wasm-ld instead gives a strong
/// stub a table slot when the first live relocation it scans against the
/// symbol takes its address (LLD #60806).
pub fn order_stubs(
    objects: &[Object<'_>],
    live_code: &Reachable,
    live_data: &Reachable,
    function_index: impl Fn((usize, usize)) -> bool,
    references: Vec<((usize, usize), u32, bool)>,
) -> Vec<Stub> {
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
        let referring: HashSet<usize> = (object.symbols.iter().enumerate())
            .filter(|(_, s)| s.kind == 0 && s.undefined() && weak_names.contains(s.name))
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
    references
        .into_iter()
        .filter(|&(r, _, weak)| {
            let s = symbol(r);
            (!s.weak() || !strong.contains(s.name))
                && (!weak || called.contains(s.name) || function_index(r))
                && seen.insert(s.name)
        })
        .map(|(symbol, ty, weak)| Stub { symbol, ty, weak })
        .collect()
}
