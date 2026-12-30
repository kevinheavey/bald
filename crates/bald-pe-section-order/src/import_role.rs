//! Which DLL an object of an import library belongs to, and where it goes among the pieces of its import table.

use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Ordering;

/// The front of a DLL's pieces, which has the row of the import table.
pub const HEAD: u8 = 0;
pub const MEMBER: u8 = 1;
pub const TAIL: u8 = 2;

/// An object's DLL, by its head, and its place there.
pub type Role = (Vec<u8>, u8);

/// The names that show it. A DLL goes by its head: a symbol for its row, or for its descriptor if it is loaded late.
#[derive(Default)]
pub struct Names {
    pub heads: FxHashSet<Vec<u8>>,
    /// The head of the DLL whose pieces end with the object that defines a symbol.
    pub tails: FxHashMap<Vec<u8>, Vec<u8>>,
    /// The head of each late DLL, by the symbols of the object that has it.
    pub late: FxHashMap<Vec<u8>, Vec<u8>>,
}

/// The DLL and the role of an object that is no head. Its `.idata$7` sections lead to the symbols `leads`, and `wanted`
/// and `defined` are its external symbols.
pub fn role(names: &Names, leads: &[&[u8]], wanted: &[&[u8]], defined: &[&[u8]]) -> Option<Role> {
    for &name in leads {
        if names.heads.contains(name) {
            return Some((name.to_vec(), MEMBER));
        }
    }
    for &name in wanted {
        if names.heads.contains(name) {
            return Some((name.to_vec(), MEMBER));
        }
    }
    for &name in wanted {
        if let Some(head) = names.late.get(name) {
            return Some((head.clone(), MEMBER));
        }
    }
    for &name in defined {
        if let Some(head) = names.tails.get(name) {
            return Some((head.clone(), TAIL));
        }
    }
    None
}

/// Numbers that are in the order of the objects' keys, and of the roles where the keys are the same. None if no object
/// has a key.
pub fn ranks(par: &bald_par::Par, keys: &[Option<Vec<u8>>], roles: &[u8]) -> Vec<usize> {
    let mut sorted: Vec<&[u8]> = Vec::new();
    for key in keys {
        let Some(key) = key else {
            continue;
        };
        sorted.push(key);
    }
    if sorted.is_empty() {
        return Vec::new();
    }
    sorted.sort_unstable();
    (par.iter(keys).zip(roles))
        .map(|(key, &role)| {
            let before = match key {
                Some(key) => {
                    let key: &[u8] = key;
                    1 + sorted.partition_point(|&other| other.cmp(key) == Ordering::Less)
                }
                None => 0,
            };
            before * 3 + usize::from(role)
        })
        .collect()
}
