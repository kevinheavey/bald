//! Whether the COMDATs a changed object discards are ones a full link
//! would discard too.
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_comdat::Comdat;
use bald_pe_incr_state::state::State;

/// Whether the full link kept the name as a COMDAT whose copies all select
/// `IMAGE_COMDAT_SELECT_ANY`, so that the first copy in input order wins;
/// `None` for a name the full link did not have.
pub fn any_comdat(state: &State, key: u128) -> Option<bool> {
    let at = state.names.search(key).ok()?;
    Some(
        state.any_comdats.get(at / 64).is_some_and(|word| word >> (at % 64) & 1 == 1)
            && state.content_comdats.binary_search(&key).is_err(),
    )
}

/// A name whose COMDAT copies a full link must compare again for this
/// object: one the image kept from the object's COMDAT (`own`) and that the
/// object now defines ordinarily, or one it selects as ANY where some copy
/// is compared by its contents. A full link checks those against every other
/// object's copy, which the state does not list, and may refuse them.
pub fn policy_change<'a>(
    par: &bald_par::Par,
    state: &State,
    object: &'a CoffObject<'_>,
    (roles, symbol_keys): (&[Option<Comdat>], &[u128]),
    keep: &[Option<bool>],
    own: &rustc_hash::FxHashSet<u128>,
) -> Option<&'a [u8]> {
    use rayon::prelude::*;
    let compared = |k: u128| state.content_comdats.binary_search(&k).is_ok();
    let selected_any = |k: u128| {
        any_comdat(state, k).unwrap_or_else(|| {
            state.patch_comdats.contains_key(&k) || state.added.get(k).is_some_and(|binding| binding.is_any_comdat())
        })
    };
    let changed = |(symbol, &k): (bald_coff_types::Symbol, &u128)| {
        let si = usize::try_from(symbol.section_number).ok()?.checked_sub(1)?;
        if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || keep.get(si).copied().flatten().is_none() {
            return None;
        }
        let changed = match roles[si] {
            None => own.contains(&k) && (selected_any(k) || compared(k)),
            Some(Comdat::Leader { selection, .. }) => selection.is_any() && compared(k),
            Some(_) => false,
        };
        changed.then(|| object.symbol_name(&symbol))
    };
    // An edit can lay out thousands of small objects.
    if object.symbols.len() < 1024 {
        return object.symbols.iter().zip(symbol_keys).find_map(changed);
    }
    object.symbols.par_iter(par).zip(symbol_keys).find_map_first(changed)
}

/// Whether every COMDAT the object discards is one a full link would also
/// discard, when its discarded copies are not the full link's (an edit
/// that adds or renames an inline function or a string literal): each is
/// selected as ANY, as is the copy kept, which an object before this one
/// in input order holds, so the first copy wins either way; and the copy
/// defines no other name that only it might provide. `Some` with the names
/// whose kept copy, identical, is in an object after this one.
#[expect(clippy::too_many_arguments, reason = "the parallel-work token beside the patch's facts")]
pub fn hold<'i>(
    par: &bald_par::Par,
    state: &State,
    oi: usize,
    object: &CoffObject<'_>,
    (roles, leader_keys): (&[Option<Comdat>], &[u128]),
    keep: &[Option<bool>],
    image: &dyn Fn(usize, usize) -> Option<std::borrow::Cow<'i, [u8]>>,
    contents_hold: bool,
) -> Option<Vec<u128>> {
    use bald_coff_types::IMAGE_COMDAT_SELECT_ANY;
    // A section defining an external name besides its leader's, found in
    // one pass: an object can discard tens of thousands of COMDATs.
    // ...and each leader's offset in its section.
    let mut others = vec![false; object.sections.len()];
    let mut leader_values = vec![None; object.sections.len()];
    for symbol in object.symbols.iter() {
        let Some(si) = usize::try_from(symbol.section_number).ok().and_then(|n| n.checked_sub(1)) else { continue };
        if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && let Some(Some(Comdat::Leader { key, .. })) = roles.get(si)
        {
            if object.symbol_name(&symbol) != key.name(object) {
                others[si] = true;
            } else {
                leader_values[si].get_or_insert(symbol.value);
            }
        }
    }
    // Where the full link put a name, nothing since moved it: its owner is
    // the full link's unless this patch placed that object again, found by
    // bisection.
    let full_owner = |rva: u64| {
        let owners = state.owners.get()?;
        let last = owners.partition_point(|o| o.0 <= rva).checked_sub(1)?;
        let first = owners[..last].partition_point(|o| o.0 < owners[last].0);
        (owners[first..=last].iter()).filter(|o| rva < o.1 && !state.placed.contains(o.2)).map(|o| o.2 as usize).min()
    };
    let added = |k: u128| state.added.contains(k);
    // Each discard in parallel: Ok(None) holds, Ok(Some) if its bytes are the
    // image copy's (read after, on this thread), Err does not.
    let hold = |(si, role): (usize, &Option<Comdat>)| -> Result<Option<(usize, u64, u32)>, ()> {
        let Some(Comdat::Leader { selection, .. }) = role else { return Ok(None) };
        if keep[si] != Some(false) {
            return Ok(None);
        }
        if contents_hold && selection.content_sensitive() {
            return Ok(None);
        }
        if !selection.is_any() || others[si] {
            return Err(());
        }
        let k = leader_keys[si];
        let kept_any = match any_comdat(state, k) {
            Some(any) => any,
            // A name a patch added: kept as ANY by this patch or an earlier one.
            None => {
                state.patch_comdats.get(&k) == Some(&IMAGE_COMDAT_SELECT_ANY)
                    || state.added.get(k).is_some_and(|binding| binding.is_any_comdat())
            }
        };
        let Some(bald_pe_incr_model::Resolved::Defined { rva, .. }) = state.resolve_key(k) else { return Err(()) };
        let owner = if added(k) { state.owner_of(rva) } else { full_owner(rva).or_else(|| state.owner_of(rva)) };
        // A copy later in input order is the one a full link now drops for
        // this one; keeping it is alike when it holds the same code and data
        // and refers to the same places. Load order is the recorded selection
        // order (`bald_pe_incr_load_order::loads_before`), and only among the full link's objects
        // (`State::modules`), not members patches pulled.
        match owner {
            Some(owner)
                if kept_any && bald_pe_incr_load_order::loads_before(state, owner, oi) && oi < state.modules =>
            {
                Ok(None)
            }
            Some(owner) if kept_any && owner != oi => leader_values[si].map(|value| Some((si, rva, value))).ok_or(()),
            _ => Err(()),
        }
    };
    use rayon::prelude::*;
    let compare: Result<Vec<_>, ()> = par.iter(roles).enumerate().filter_map(|role| hold(role).transpose()).collect();
    let compare = compare.ok()?;
    compare
        .into_iter()
        .map(|(si, rva, value)| crate::same_copy(state, object, si, (rva, value), image).then_some(leader_keys[si]))
        .collect()
}

/// A COMDAT whose copy the image keeps from a later object than a full link
/// would (`State::shadowed`), where the object holds that copy or one before it
/// and the edit makes the two differ, or brings data the other may not: its name.
pub fn shadowed_change<'o, 'i>(
    state: &State,
    (oi, object): (usize, &'o CoffObject<'_>),
    (roles, leader_keys): (&[Option<Comdat>], &[u128]),
    keep: &[Option<bool>],
    image: &dyn Fn(usize, usize) -> Option<std::borrow::Cow<'i, [u8]>>,
) -> Option<&'o [u8]> {
    if state.shadowed.is_empty() {
        return None;
    }
    let bring = std::cell::OnceCell::new();
    object.symbols.iter().find_map(|symbol| {
        let si = usize::try_from(symbol.section_number).ok()?.checked_sub(1)?;
        let Some(Comdat::Leader { key, .. }) = roles.get(si).copied().flatten() else { return None };
        let shadowed = symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && object.symbol_name(&symbol) == key.name(object)
            && state.shadowed.binary_search(&leader_keys[si]).is_ok();
        if shadowed && bring.get_or_init(|| bald_pe_comdat::bring_data(object, roles))[si] {
            return Some(key.name(object));
        }
        let shadowed = shadowed && keep[si].is_some();
        let Some(bald_pe_incr_model::Resolved::Defined { rva, .. }) =
            shadowed.then(|| state.resolve_key(leader_keys[si])).flatten()
        else {
            return None;
        };
        // One after the image's copy is no link's choice.
        let after = |owner| bald_pe_incr_load_order::loads_before(state, owner, oi);
        if keep[si] == Some(false) && state.owner_of(rva).is_some_and(after) {
            return None;
        }
        (!crate::same_copy(state, object, si, (rva, symbol.value), image)).then(|| key.name(object))
    })
}
