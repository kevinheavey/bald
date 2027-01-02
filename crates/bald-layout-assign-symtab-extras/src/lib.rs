//! Output symbol table records beyond the inputs' own symbols: GNU
//! `-z unique-symbol` local numbering and SPARC register reservations.
use bald_input_storage::LinkStorage;
use bald_layout_locals::LocalChunk;

pub mod registers;

/// GNU `-z unique-symbol` numbers each name's locals across the link in hex.
pub fn number_locals<'link>(storage: &'link LinkStorage, chunks: &mut [LocalChunk<'link>]) {
    let mut counts: rustc_hash::FxHashMap<&[u8], u32> = rustc_hash::FxHashMap::default();
    let names: Vec<Vec<Vec<u8>>> = chunks
        .iter()
        .map(|chunk| {
            chunk
                .records()
                .map(|(sym, name)| {
                    if name.is_empty() || matches!(sym.st_info & 0xf, 3 | 4) {
                        return Vec::new();
                    }
                    let count = counts.entry(name).or_insert(0);
                    *count += 1;
                    [name, format!(".{:x}", *count - 1).as_bytes()].concat()
                })
                .collect()
        })
        .collect();
    let names = storage.retain(names);
    for (chunk, names) in chunks.iter_mut().zip(names.iter()) {
        let renamed: Vec<_> = chunk
            .records()
            .zip(names)
            .map(|((sym, name), numbered)| (sym, if numbered.is_empty() { name } else { &numbered[..] }))
            .collect();
        *chunk = LocalChunk::Full(storage.retain_copy_slice(renamed));
    }
}
