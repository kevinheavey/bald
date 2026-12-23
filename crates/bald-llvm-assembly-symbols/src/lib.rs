//! The names that bitcode's module assembly defines or refers to, read from
//! its symbol table without LLVM.
use bald_llvm_irsymtab::{bitstream, has_symbol_layout, range, word};

/// Bytes in one storage::Symbol.
const SYMBOL_SIZE: usize = 24;
// storage::Symbol::FlagBits.
const FB_UNDEFINED: usize = 1 << 3;
const FB_GLOBAL: usize = 1 << 10;
const FB_FORMAT_SPECIFIC: usize = 1 << 11;

/// The global names that bitcode `data`'s module assembly defines (true) or
/// refers to (false). LLVM lists such a name apart from the IR's own symbols,
/// so one the IR defines and the assembly refers to has two entries. Empty
/// when the file carries no table this reader understands.
pub fn assembly_symbols(data: &[u8]) -> Vec<(&[u8], bool)> {
    read(data).unwrap_or_default()
}

fn read(data: &[u8]) -> Option<Vec<(&[u8], bool)>> {
    let bitstream::Tables { symbols: table, strings, modules } = bitstream::extract(data).ok()?;
    if !has_symbol_layout(table) || word(table, 16).ok()? != modules {
        return None;
    }
    let symbols = range::<28, SYMBOL_SIZE>(table, table).ok()?;
    let mut names = Vec::new();
    for symbol in symbols.as_chunks::<SYMBOL_SIZE>().0 {
        let flags = word(symbol, 20).ok()?;
        // storage::Symbol::IRName is empty for what is not an IR symbol.
        if word(symbol, 12).ok()? == 0 && flags & FB_GLOBAL != 0 && flags & FB_FORMAT_SPECIFIC == 0 {
            names.push((range::<0, 1>(symbol, strings).ok()?, flags & FB_UNDEFINED == 0));
        }
    }
    Some(names)
}
