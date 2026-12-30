//! Which definition each name gets: the first strong one, else the first weak
//! one. Threads go through the objects in any order and keep the least of each
//! name's positions.

use bald_macho_types::{N_WEAK_REF, Nlist64, REFERENCED_DYNAMICALLY};

/// Some definition is not weak.
pub const STRONG: u8 = 1;
/// Some definition is weak.
pub const WEAK: u8 = 2;
/// Some weak definition is neither private extern nor auto-hidden.
pub const VISIBLE: u8 = 4;
/// Some weak definition is private extern.
pub const PRIVATE: u8 = 8;

/// Set in the position of a weak definition, which so comes after every
/// strong one.
const LATER: u64 = 1 << 63;

/// Whether a symbol defines its name for other files. Tentative storage and
/// `N_INDR` are not among these.
#[inline]
pub fn defines(symbol: &Nlist64) -> bool {
    !symbol.is_stab() && symbol.is_ext() && (symbol.is_defined_sect() || symbol.is_absolute())
}

/// What a definition is. `first` gives the first letter of its name.
#[inline]
pub fn kind<F: Fn() -> u8>(symbol: &Nlist64, first: F) -> u8 {
    if !symbol.is_weak_def() {
        STRONG
    } else if symbol.is_private_ext() {
        WEAK | PRIVATE
    } else if symbol.n_desc & N_WEAK_REF != 0 || (first() == b'l' && symbol.n_desc & REFERENCED_DYNAMICALLY == 0) {
        // Every user has its own copy, so it is as hidden.
        WEAK
    } else {
        WEAK | VISIBLE
    }
}

/// A number for each name that threads only lower.
pub trait Least {
    fn load(&mut self, name: usize) -> u64;
    /// Give the name this number if that is lower.
    fn lower(&mut self, name: usize, number: u64);
}

/// Bits for each name that threads only set.
pub trait Kinds {
    fn load(&mut self, name: usize) -> u8;
    /// Set these bits. Returns those that were set before.
    fn set(&mut self, name: usize, bits: u8) -> u8;
}

/// Where a definition is among all symbols of all objects.
#[inline]
pub fn position(object: usize, symbol: usize) -> u64 {
    (object as u64) << 32 | symbol as u64
}

/// Most copies of a definition lose, and need no exclusive hold of the entry.
#[inline]
fn least<L: Least>(table: &mut L, name: usize, number: u64) {
    if number < table.load(name) {
        table.lower(name, number);
    }
}

/// Count one definition of a name. `kind` is `STRONG`, or `WEAK` and what else
/// holds for a weak one. Returns whether another strong one came before a
/// strong one.
#[inline]
pub fn offer<L: Least, K: Kinds>(
    (first, chosen): (&mut L, &mut L),
    kinds: &mut K,
    name: usize,
    kind: u8,
    position: u64,
) -> bool {
    least(first, name, position);
    if kind == STRONG {
        least(chosen, name, position);
        kinds.set(name, STRONG) & STRONG != 0
    } else {
        least(chosen, name, position | LATER);
        if kind & !kinds.load(name) != 0 {
            kinds.set(name, kind);
        }
        false
    }
}

/// The object and symbol of the definition that a name gets, for the name's
/// first definition of all, and none for its others. `first` and `chosen` are
/// what all threads left of the name.
#[inline]
pub fn choice(first: u64, chosen: u64, position: u64) -> Option<(usize, usize)> {
    if first != position {
        return None;
    }
    let chosen = chosen & !LATER;
    Some(((chosen >> 32) as usize, chosen as u32 as usize))
}
