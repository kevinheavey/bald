use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

use bald_macho_ids::InputSymbolId;
use bald_macho_input::MachoObject;
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_types::N_WEAK_REF;
use rayon::prelude::*;

/// No object defines the name.
const NONE: u64 = u64::MAX;
/// The name has a definition that is not looked at here, or that another
/// image may replace.
const UNKNOWN: u64 = 0;
const WEAK: u64 = 1 << 63;

/// The definition each name is bound to for good when the image is linked:
/// the one [`Chosen`] finds.
///
/// Left out are names with an absolute or common definition, and names dyld
/// may bind to another image's weak definition.
#[derive(Default)]
pub struct Winners {
    /// By name, the least of its definitions' positions plus one, where
    /// every weak definition comes after every strong one.
    names: Vec<AtomicU64>,
}

impl Winners {
    /// With `hidden_weak`, a weak definition counts unless some copy of it
    /// is exported; without, none does.
    pub fn new(par: &bald_par::Par, objects: &[MachoObject], object_names: &ObjectNames, hidden_weak: bool) -> Self {
        let rows: Vec<Vec<(NameId, u64)>> = (par.iter(objects).enumerate())
            .map(|(oi, object)| {
                (object.symbols.iter().enumerate())
                    .filter(|(_, symbol)| symbol.is_ext() && !symbol.is_stab())
                    .filter_map(|(si, symbol)| {
                        let weak = symbol.is_weak_def();
                        let key = if symbol.is_defined_sect() {
                            let exported = !symbol.is_private_ext() && symbol.n_desc & N_WEAK_REF == 0;
                            if weak && (!hidden_weak || exported) {
                                UNKNOWN
                            } else if object.is_lto_weak_loser(si) {
                                return None;
                            } else {
                                key(oi, si, weak)
                            }
                        } else if symbol.is_absolute() || symbol.n_value != 0 {
                            UNKNOWN
                        } else {
                            return None;
                        };
                        Some((object_names.get(InputSymbolId::from_indices_unchecked(oi, si)), key))
                    })
                    .collect()
            })
            .collect();
        let count = (par.iter(&rows)).filter_map(|row| row.iter().map(|(name, _)| name.index() + 1).max()).max();
        let names: Vec<AtomicU64> = (0..count.unwrap_or(0)).map(|_| AtomicU64::new(NONE)).collect();
        par.iter(&rows).for_each(|row| {
            for &(name, key) in row {
                names[name.index()].fetch_min(key, Relaxed);
            }
        });
        Self { names }
    }

    #[inline]
    pub fn get(&self, name: NameId) -> Option<InputSymbolId> {
        let key = self.names.get(name.index())?.load(Relaxed);
        if matches!(key, NONE | UNKNOWN) {
            return None;
        }
        Some(position(key))
    }
}

/// A definition's position plus one, where every weak one comes after every
/// strong one.
fn key(object: usize, symbol: usize, weak: bool) -> u64 {
    (if weak { WEAK } else { 0 } | (object as u64) << 32 | symbol as u64) + 1
}

fn position(key: u64) -> InputSymbolId {
    let position = (key - 1) & !WEAK;
    InputSymbolId::from_indices_unchecked((position >> 32) as usize, position as u32 as usize)
}

/// Each external name's definition as resolution will choose it: the first
/// strong one, else the first weak one.
pub struct Chosen(Vec<AtomicU64>);

impl Chosen {
    /// Every name is among the first `name_count`.
    pub fn new(par: &bald_par::Par, objects: &[MachoObject], object_names: &ObjectNames, name_count: usize) -> Self {
        let names: Vec<AtomicU64> = std::iter::repeat_with(|| AtomicU64::new(NONE)).take(name_count).collect();
        par.iter(objects).enumerate().for_each(|(oi, object)| {
            for (si, symbol) in object.symbols.iter().enumerate() {
                if symbol.is_stab() || !symbol.is_ext() || !symbol.is_defined_sect() || object.is_lto_weak_loser(si) {
                    continue;
                }
                let (name, key) = (
                    object_names.get(InputSymbolId::from_indices_unchecked(oi, si)),
                    key(oi, si, symbol.is_weak_def()),
                );
                // Most copies lose, and need no exclusive hold of the entry.
                if key < names[name.index()].load(Relaxed) {
                    names[name.index()].fetch_min(key, Relaxed);
                }
            }
        });
        Self(names)
    }

    #[inline]
    pub fn get(&self, name: NameId) -> Option<InputSymbolId> {
        let key = self.0[name.index()].load(Relaxed);
        (key != NONE).then(|| position(key))
    }

    /// Give `alias` the definition of `real`, if that has one; whether this
    /// changed it.
    pub fn alias(&mut self, real: NameId, alias: NameId) -> bool {
        let key = *self.0[real.index()].get_mut();
        key != NONE && std::mem::replace(self.0[alias.index()].get_mut(), key) != key
    }
}
