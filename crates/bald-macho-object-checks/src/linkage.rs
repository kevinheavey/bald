//! What the symbols of an object mean to the search of archives.

use bald_macho_types::{N_ABS, N_INDR, N_SECT, N_UNDF, Nlist64};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Linkage {
    /// No other file sees it.
    Own,
    Defined,
    /// It defines its name, and refers to the name that it stands for even
    /// when the assembler omitted an undefined symbol for that.
    Indirect,
    Undefined,
}

/// Tentative storage satisfies a reference just as a section definition does.
#[inline]
pub fn linkage(symbol: &Nlist64) -> Linkage {
    if symbol.is_stab() || !symbol.is_ext() {
        return Linkage::Own;
    }
    match symbol.n_type_field() {
        N_SECT | N_ABS => Linkage::Defined,
        N_INDR => Linkage::Indirect,
        N_UNDF if symbol.n_sect == 0 => {
            if symbol.n_value == 0 {
                Linkage::Undefined
            } else {
                Linkage::Defined
            }
        }
        _ => Linkage::Own,
    }
}

/// Takes the names that a file's symbols define and refer to. Each symbol
/// comes with its row.
pub trait Names<E> {
    fn define(&mut self, row: usize, symbol: &Nlist64);
    fn want(&mut self, row: usize, symbol: &Nlist64);
    /// The name that this symbol stands for.
    fn want_target(&mut self, row: usize, symbol: &Nlist64) -> Result<(), E>;
}

/// Go through the symbols of a file in their order.
#[expect(clippy::explicit_counter_loop, reason = "the proofs follow the counter")]
#[inline]
pub fn search<E, I: Iterator<Item = Result<Nlist64, E>>, S: Names<E>>(symbols: I, names: &mut S) -> Result<(), E> {
    let mut row = 0;
    for symbol in symbols {
        let symbol = symbol?;
        match linkage(&symbol) {
            Linkage::Own => {}
            Linkage::Defined => names.define(row, &symbol),
            Linkage::Indirect => {
                names.define(row, &symbol);
                names.want_target(row, &symbol)?;
            }
            Linkage::Undefined => names.want(row, &symbol),
        }
        row += 1;
    }
    Ok(())
}
