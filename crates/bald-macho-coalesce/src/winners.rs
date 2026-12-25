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
/// the one [`super::chosen_definitions`] finds, by symbol.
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
                                (if weak { WEAK } else { 0 } | (oi as u64) << 32 | si as u64) + 1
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
        let position = (key - 1) & !WEAK;
        Some(InputSymbolId::from_indices_unchecked((position >> 32) as usize, position as u32 as usize))
    }
}
