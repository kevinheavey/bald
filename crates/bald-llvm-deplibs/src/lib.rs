//! Dependent-library specifiers from LLVM bitcode, without loading LLVM.
use bald_llvm_irsymtab::{bitstream, has_symbol_layout, range, word};

/// Library specifiers carried by bitcode's IR symbol table, including
/// archive members. Unknown layouts retain the ordinary opaque-IR fallback.
pub fn dependent_libraries(data: &[u8]) -> Option<Vec<&[u8]>> {
    let tables = bitstream::extract(data).ok()?;
    if !has_symbol_layout(tables.symbols) || word(tables.symbols, 16).ok()? != tables.modules {
        return None;
    }
    range::<68, 8>(tables.symbols, tables.symbols)
        .ok()?
        .as_chunks::<8>()
        .0
        .iter()
        .map(|entry| range::<0, 1>(entry, tables.strings).ok())
        .collect()
}
