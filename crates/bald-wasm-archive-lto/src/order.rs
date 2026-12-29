//! The order of the inputs to LTO.
use bald_wasm_object::object::Object;

/// COMDAT ownership and LLVM module submission use parse starts, including
/// extracted members immediately after the object that requested them.
pub fn parse_ranks(
    objects: &[Object<'_>],
    lto: &bald_wasm_lto::lto::Lto<'_>,
    parse: &[usize],
) -> hashbrown::HashMap<String, usize> {
    let bitcode: Vec<_> = lto.raw_inputs().map(|(name, _)| name).collect();
    parse
        .iter()
        .enumerate()
        .map(|(rank, &file)| {
            let name = if file < objects.len() { objects[file].name.as_str() } else { bitcode[file - objects.len()] };
            (name.to_owned(), rank)
        })
        .collect()
}

/// Bitcode symbols in libLTO's order; names nothing else spells cannot
/// extract a member. `spelled` collects bitcode definitions of such names,
/// given IDs after the interned ones, when asked.
pub fn symbols(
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
