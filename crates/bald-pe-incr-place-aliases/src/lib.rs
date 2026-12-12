//! Names a re-placed object's aliases may now bind otherwise than the full
//! link did, which refuse the patch (`bald_pe_incr_place::place`).
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_incr_state::state::State;
use rustc_hash::FxHashMap;

/// A weak alias of the object's for a name another object's archive member
/// defines. A full link pulls no member for a name a loose object already
/// aliases, so the alias may now win over the member the image holds. An
/// alias the full link saw lose to the member stands, as does one the name
/// resolved through (MSVC's `??_E` aliasing a `??_G` whose COMDAT copy was
/// another member's: taken for a member's definition, it refused every
/// re-placing patch of CMake's MSVC Debug build), and every alias of an
/// object unchanged since the full link (a recorded user a patch replays).
pub fn alias_over_member<'o>(state: &State, oi: usize, object: &'o CoffObject<'_>) -> Option<&'o [u8]> {
    let key = bald_pe_incr_state::state::name_key;
    let unchanged = std::cell::OnceCell::new();
    let unchanged = || {
        *unchanged.get_or_init(|| bald_pe_write_plan::coff_bytes_digest(object.data) == Some(state.objects[oi].digest))
    };
    (0..object.symbols.len()).find_map(|index| {
        let target = object.weak_fallback_index(bald_coff_types::SymbolId::from_usize_unchecked(index))?;
        let name = object.symbol_name(&object.symbols[index]);
        let Some(bald_pe_incr_model::Resolved::Defined { rva, .. }) = state.resolve(name) else {
            return None;
        };
        if (state.kept_aliases).binary_search(&(oi as u32, key(name))).is_ok() {
            return None;
        }
        let target = object.symbols.get(target.index()).map(|symbol| object.symbol_name(symbol));
        if target.and_then(|target| state.resolve(target)).is_some_and(
            |resolved| matches!(resolved, bald_pe_incr_model::Resolved::Defined { rva: at, .. } if at == rva),
        ) || unchanged()
        {
            return None;
        }
        let definer = state.owner_of(rva)?;
        (definer != oi && state.objects[definer].name.ends_with(')')).then_some(name)
    })
}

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
            now.entry(k).or_insert((object.symbol_name(symbol), 0)).1 |= if symbol.section_number > 0 { 2 } else { 1 };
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
