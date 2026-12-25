//! Whether a changed object meets the names lld-link may alias
//! (`State::chain_names`) as before.

use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_incr_state::state::State;
use rustc_hash::FxHashMap;

/// A name of `State::chain_names` the object now refers to or defines other
/// than as before: lld-link may now apply, or no longer apply, an alias to it.
pub fn chain_change(state: &State, oi: usize, object: &CoffObject<'_>, keys: &[u128]) -> Option<String> {
    if state.chain_names.is_empty() {
        return None;
    }
    let old = |k: u128| {
        (state.chain_names)
            .binary_search_by(|&(n, o, _)| (n, o).cmp(&(k, oi as u32)))
            .map_or(0, |i| state.chain_names[i].2)
    };
    let mut now: FxHashMap<u128, (&[u8], u8)> = FxHashMap::default();
    for (symbol, &k) in object.symbols.iter().zip(keys) {
        if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && (state.chain_names).binary_search_by(|&(n, o, _)| (n, o).cmp(&(k, u32::MAX))).is_ok()
        {
            now.entry(k).or_insert((object.symbol_name(&symbol), 0)).1 |= if symbol.section_number > 0 { 2 } else { 1 };
        }
    }
    if let Some((_, &(name, _))) = now.iter().find(|&(&k, &(_, bits))| old(k) != bits) {
        return Some(format!("`{}`", String::from_utf8_lossy(name)));
    }
    // A name the old object mentioned and the new one does not.
    (state.chain_names.iter())
        .find(|&&(k, o, _)| o == oi as u32 && !now.contains_key(&k))
        .map(|_| "a name it no longer mentions".to_string())
}
