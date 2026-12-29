//! The rows by which the archive replay knows the symbols of a file.
use crate::object::{Object, Symbol};
use bald_wasm_load_symbols::{FileSymbols, Symbol as Row};

/// Who numbers the names of a file's symbols, and learns what it refers to
/// and defines as they are recorded.
pub trait Numbers<'a> {
    type Error;
    /// The number of a name that the file refers to.
    fn reference(&mut self, symbol: &Symbol<'a>) -> Result<usize, Self::Error>;
    /// The number of a name that the file defines, by its symbol `index`.
    fn definition(&mut self, symbol: &Symbol<'a>, index: usize, discarded: bool) -> Result<usize, Self::Error>;
}

/// Record each symbol of a file that others see. A definition that a COMDAT
/// group currently discards is recorded too: parse-order replay can make it
/// prevail.
pub fn record<'a, N: Numbers<'a>>(
    rows: &mut FileSymbols<'_>,
    object: &Object<'a>,
    numbers: &mut N,
) -> Result<(), N::Error> {
    for (index, symbol) in object.symbols.iter().enumerate() {
        if symbol.undefined() {
            let id = numbers.reference(symbol)?;
            rows.push(Row::new(id, index, false).with_weak(symbol.weak()));
        } else if !symbol.local() && symbol.kind != 3 {
            let id = numbers.definition(symbol, index, object.discarded(symbol))?;
            rows.push(Row::new(id, index, true).with_weak(symbol.weak()).with_grouped(object.grouped(symbol)));
        }
    }
    Ok(())
}
