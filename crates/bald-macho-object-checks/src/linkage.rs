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
