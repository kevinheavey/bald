//! Replays the order in which wasm-ld loads the inputs of a link with archives.
#![forbid(unsafe_code)]

use bald_wasm_load_order::load_order;
use bald_wasm_options::Options;
use hashbrown::{HashMap, HashSet};

/// Where a library is among the inputs, and the names it defines first, in
/// export order: the order wasm-ld adds them to its symbol table.
pub type LibraryInput = ((usize, usize, usize), Vec<String>);
pub type Shared<'x> = (&'x HashMap<String, usize>, &'x [LibraryInput]);

/// What wasm-ld's load order replays, as archive resolution has it.
pub struct Sources<'x, 'a> {
    pub opts: &'x Options,
    pub names: &'x bald_wasm_names::names::Names<'a>,
    pub eager: usize,
    pub positions: &'x [usize],
    pub definitions: &'x [&'x [usize]],
    pub providers: &'x bald_archive_providers::IdMemberOrder,
    pub members: &'x [Option<usize>],
    pub symbols: &'x bald_wasm_load_symbols::Symbols,
    pub bitcode_positions: &'x [(usize, usize)],
    pub bitcode_members: &'x [Option<usize>],
    pub selected_for: &'x [Option<usize>],
    pub shared: Shared<'x>,
    /// Whether the link asks for `__wasm_call_dtors` after its inputs.
    pub dtors: bool,
    pub runtime_roots: &'x [usize],
    /// See bald_wasm_load_order_types::Input::complete.
    pub complete: bool,
    pub wrapped: &'x [String],
    pub variants: &'x [bald_wasm_signature_variants::Variant],
    /// See bald_wasm_load_order_types::Input::met; empty unless LTO is about to run.
    pub met: &'x [bald_wasm_signature_variants::Variant],
    pub met_names: &'x std::collections::HashSet<usize>,
}

/// The numbers of the names that the command asks for after its inputs, as wasm-ld asks. No file mentions the others.
fn asked(
    names: &bald_wasm_names::names::Names<'_>,
    undefined: &[String],
    exports: &[&str],
    entry: Option<&str>,
    dtors: bool,
) -> Vec<usize> {
    let mut known = Vec::with_capacity(undefined.len() + exports.len() + 2);
    for name in undefined {
        note(names, name, &mut known);
    }
    for name in exports {
        note(names, name, &mut known);
    }
    if let Some(name) = entry {
        note(names, name, &mut known);
    }
    if dtors {
        note(names, "__wasm_call_dtors", &mut known);
    }
    known
}

fn note(names: &bald_wasm_names::names::Names<'_>, name: &str, known: &mut Vec<usize>) {
    if let Some(id) = names.find(name) {
        known.push(id);
    }
}

/// Replay wasm-ld's load order, with `generated` LTO objects last.
pub fn replay(
    sources: &Sources<'_, '_>,
    active: &[bool],
    lto: &bald_wasm_lto::lto::Lto<'_>,
    generated: &[usize],
    mut spelled: Option<&mut Vec<String>>,
) -> bald_wasm_load_order_types::Order {
    let &Sources { opts, names, symbols, shared, .. } = sources;
    // Replay post-input roots before wrapping, in wasm-ld order.
    let exports =
        bald_llvm_string_set::string_set_order(opts.export_if_defined.iter().chain(&opts.exports).map(String::as_str));
    let entry = opts.module.entry.as_deref().filter(|_| !opts.relocatable());
    let mut roots = asked(names, &opts.undefined, &exports, entry, sources.dtors);
    for wrapped in sources.wrapped {
        roots.extend(names.find(&format!("__real_{wrapped}")));
        roots.extend(names.find(&format!("__wrap_{wrapped}")));
    }
    // Speculative runtime IR is loaded before codegen discovers references.
    // Replay those roots here so all definitions in their selected members
    // precede generated references to sibling libcalls.
    roots.extend_from_slice(sources.runtime_roots);
    let bitcode = bitcode_symbols(lto, names, spelled.as_deref_mut());
    let libraries: Vec<_> = (shared.1.iter())
        .map(|(at, defined)| (*at, defined.iter().filter_map(|name| names.find(name)).collect()))
        .collect();
    load_order::order(&bald_wasm_load_order_types::Input {
        trace: opts.input_trace.is_some() || opts.why_extract.is_some(),
        eager: sources.eager,
        positions: sources.positions,
        definitions: sources.definitions,
        provider: &|id| sources.providers.first_provider(id),
        members: sources.members,
        symbols,
        bitcode: &bitcode,
        bitcode_positions: sources.bitcode_positions,
        bitcode_members: sources.bitcode_members,
        selected_for: sources.selected_for,
        roots: &roots,
        complete: sources.complete,
        generated,
        active,
        names: names.symbol_count() + spelled.map_or(0, |spelled| spelled.len()),
        libraries: &libraries,
        variants: sources.variants,
        met: sources.met,
        met_names: sources.met_names,
    })
}

/// For each name that wasm-ld meets defined more than once, a bitcode file
/// taking part, the file defining it first: an LTO input, or None for an
/// object. Between equally weak definitions LTO keeps that one, as wasm-ld
/// does. Also the replayed order, for its unselected and unreached members.
pub fn first_met(
    sources: &Sources<'_, '_>,
    active: &[bool],
    lto: &bald_wasm_lto::lto::Lto<'_>,
) -> (HashMap<String, Option<usize>>, bald_wasm_load_order_types::Order) {
    let mut spelled = Vec::new();
    let mut order = replay(sources, active, lto, &[], Some(&mut spelled));
    let objects = active.len();
    let interned = sources.names.symbol_count();
    let mut first = (std::mem::take(&mut order.contested).into_iter())
        .filter(|&(_, first)| first < objects + lto.input_count())
        .map(|(id, first)| {
            let name = match id.checked_sub(interned) {
                Some(index) => spelled[index].clone(),
                None => sources.names.get(id).to_owned(),
            };
            (name, first.checked_sub(objects))
        })
        .collect();
    comdat_order(lto, &order.bitcode_parse, &mut first);
    (first, order)
}

/// Bitcode symbols in libLTO's order; names nothing else spells cannot
/// extract a member. `spelled` collects bitcode definitions of such names,
/// given IDs after the interned ones, when asked.
fn bitcode_symbols(
    lto: &bald_wasm_lto::lto::Lto<'_>,
    names: &bald_wasm_names::names::Names<'_>,
    mut spelled: Option<&mut Vec<String>>,
) -> bald_wasm_load_symbols::Symbols {
    let mut bitcode = bald_wasm_load_symbols::Symbols::default();
    let mut spelled_ids = hashbrown::HashMap::new();
    for (file, symbols) in lto.input_symbols().enumerate() {
        let mut file_symbols = bitcode.start(file);
        for (index, (name, flags)) in symbols.iter().enumerate() {
            let weak = matches!(flags & 0x700, 0x300 | 0x500);
            let definition = !matches!(flags & 0x700, 0x400 | 0x500);
            let id = match std::str::from_utf8(name).ok().and_then(|name| names.find(name)) {
                Some(id) => id,
                None if definition && let Some(spelled) = spelled.as_deref_mut() => {
                    let next = names.symbol_count() + spelled.len();
                    *spelled_ids.entry(name.as_ref()).or_insert_with(|| {
                        spelled.push(String::from_utf8_lossy(name).into_owned());
                        next
                    })
                }
                None => continue,
            };
            let grouped = definition && flags & bald_llvm_wasm_metadata::wasm_metadata::COMDAT != 0;
            let symbol = bald_wasm_load_symbols::Symbol::new(id, index, definition);
            file_symbols.push(symbol.with_weak(weak).with_grouped(grouped));
        }
    }
    bitcode
}

/// COMDAT ownership is decided when a module joins, before following its refs.
fn comdat_order(lto: &bald_wasm_lto::lto::Lto<'_>, order: &[usize], first: &mut HashMap<String, Option<usize>>) {
    if first.is_empty() {
        return;
    }
    let inputs: Vec<_> = lto.input_symbols().collect();
    let mut seen = HashSet::new();
    for &input in order {
        for (name, flags) in inputs[input] {
            if !matches!(flags & 0x700, 0x400 | 0x500)
                && let Ok(name) = std::str::from_utf8(name)
                && first.get(name).is_some_and(Option::is_some)
                && seen.insert(name)
                && flags & bald_llvm_wasm_metadata::wasm_metadata::COMDAT != 0
            {
                first.insert(name.to_owned(), Some(input));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_llvm_wasm_metadata::wasm_metadata::{COMDAT, Metadata};
    use bald_wasm_lto::lto::Lto;

    #[test]
    fn a_later_comdat_does_not_override_an_earlier_non_comdat_weak_definition() {
        let opts = Options::default();
        let mut lto = Lto::new();
        for (name, flags) in [("weak.bc", 0x300), ("inline.bc", 0x300 | COMDAT)] {
            let metadata = Metadata {
                adapter_symbols_ordered: true,
                triple: b"wasm32-unknown-unknown".to_vec(),
                linker_options: Vec::new(),
                symbols: vec![(std::borrow::Cow::Borrowed(b"hook"), flags)],
            };
            lto.add_metadata(name, b"", metadata, &opts).unwrap();
        }
        let mut first = HashMap::from([("hook".to_owned(), Some(0))]);
        comdat_order(&lto, &[0, 1], &mut first);
        assert_eq!(first["hook"], Some(0));
        comdat_order(&lto, &[1, 0], &mut first);
        assert_eq!(first["hook"], Some(1), "a COMDAT met first still owns its symbol");
        first.insert("hook".to_owned(), None);
        comdat_order(&lto, &[1, 0], &mut first);
        assert_eq!(first["hook"], None, "an earlier native definition remains first");
    }
}
