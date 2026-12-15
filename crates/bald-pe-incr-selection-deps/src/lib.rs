//! The selection dependencies of a changed PE object: what its new bytes
//! would make the link's archive selection fetch, as the order proofs of
//! `bald_pe_incr_selection_order` compare them with the recorded ones.
use bald_coff::CoffObject;
use bald_pe_incr_model::Resolved;
use bald_pe_incr_namespace::{self as namespace, semantic};
use bald_pe_incr_state::state::{PATCHED, State, name_key};
/// Each semantic object's index, in physical owner order.
pub fn indices(state: &State<'_>) -> Option<Vec<u32>> {
    state.objects.iter().enumerate().filter(|(_, o)| semantic(&o.name)).map(|(i, _)| u32::try_from(i).ok()).collect()
}
/// A changed namespace can consume the recorded selection order, in
/// whatever order a patch that proved a reordered selection published it
/// (`bald_pe_incr_load_order::loads_before`), but only for the objects it records: a member
/// this patch pulls in without a proof has no place in it.
pub fn require_recorded_membership(state: &State<'_>) -> Result<(), String> {
    let mut physical = indices(state).ok_or("physical owner index overflows")?;
    let recorded = state.roots.as_ref().unwrap().selection_order.as_ref().unwrap().owners.as_deref();
    if let Some(recorded) = recorded {
        let mut recorded = recorded.to_vec();
        recorded.sort_unstable();
        physical.sort_unstable();
        if recorded != physical {
            return Err("changed namespace cannot consume a selection without its new members".into());
        }
    }
    Ok(())
}
/// Whether `key` is a name the full link would bind to an import member: its
/// first definer in the link's archives is one (`namespace::dependencies`),
/// and no object of the image defines it instead (fetching the import
/// before that object loads would then make a duplicate).
fn imports(state: &State<'_>, key: u128) -> bool {
    state.importable.names.binary_search_by_key(&key, |e| e.0).is_ok()
        && !matches!(state.resolve_key(key), Some(Resolved::Defined { .. }))
}
/// Whether `object`, `state.objects[oi]`'s new bytes, has the selection
/// dependencies its owner row `recorded` holds.
pub fn same_dependencies(
    par: &bald_par::Par,
    state: &State<'_>,
    oi: usize,
    object: &CoffObject<'_>,
    recorded: &[u8],
    guid_order: bool,
) -> bool {
    dependencies(par, state, oi, object, guid_order) == recorded
        || without_additions(par, state, oi, object, guid_order) == recorded
}
/// `namespace::dependencies` as a patch sees them: import references, and
/// definitions of names the object owns and alone uses, as the full link
/// recorded users and patches since record them (`bald_pe_incr_live_users`).
pub fn dependencies(
    par: &bald_par::Par,
    state: &State<'_>,
    oi: usize,
    object: &CoffObject<'_>,
    guid_order: bool,
) -> [u8; 16] {
    state.selection_dependencies.get(oi, object.data, || work_out(par, state, oi, object, guid_order))
}
fn work_out(par: &bald_par::Par, state: &State<'_>, oi: usize, object: &CoffObject<'_>, guid_order: bool) -> [u8; 16] {
    work_out_skipping(par, state, oi, object, guid_order, &|_| false)
}
/// The dependencies `oi` had before an edit that only added references
/// which select as they did: to a name the image lacks, which `pull` takes
/// from a member whose place in load order has no effect
/// (`pull::append`), or to one a loose object or a member loaded before it
/// defines. A new reference to a member loaded after it would load that
/// member sooner, ahead of others whose COMDAT copies and initializers it
/// then precedes; it, and any reference or definition that went, stay.
pub fn without_additions(
    par: &bald_par::Par,
    state: &State<'_>,
    oi: usize,
    object: &CoffObject<'_>,
    guid_order: bool,
) -> [u8; 16] {
    let member = |o: usize| state.objects.get(o).is_some_and(|o| o.is_member());
    let added = |symbol: &bald_coff_types::Symbol| {
        if symbol.storage_class != bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
            || symbol.section_number != 0
            || symbol.value != 0
        {
            return false;
        }
        let key = name_key(object.symbol_name(symbol));
        match state.resolve_key(key) {
            // A name the image lacks: no reference to it came before.
            None => true,
            Some(Resolved::Defined { rva, .. }) => {
                bald_pe_incr_live_users::uses(state, key, oi as u32) == Some(false)
                    && state.owner_of(rva).is_some_and(|o| o < oi || !member(o))
            }
            Some(_) => false,
        }
    };
    work_out_skipping(par, state, oi, object, guid_order, &added)
}
fn work_out_skipping(
    par: &bald_par::Par,
    state: &State<'_>,
    oi: usize,
    object: &CoffObject<'_>,
    guid_order: bool,
    skip: &(dyn Fn(&bald_coff_types::Symbol) -> bool + Sync),
) -> [u8; 16] {
    // A reference the walk meets defined: an import offer (`imports`), or a
    // name an archive member fetched before this one defines. Members load
    // in image order, as the full link recorded it, unless a patch admitted a
    // reordered selection that moved members across this one
    // (`bald_pe_incr_load_order::order_stable`); command-line objects do not (a library read
    // before them loads first).
    let ordered = state.roots.as_ref().and_then(|r| r.selection_order.as_ref()).is_some()
        && bald_pe_incr_load_order::order_stable(state, oi);
    let member = |o: usize| state.objects.get(o).is_some_and(|o| o.is_member());
    let imported = |key| {
        unoffered(state, key)
            || !guid_order && imports(state, key)
            || ordered
                && member(oi)
                && !state.added.contains(key)
                && state.names.search(key).is_ok_and(|at| {
                    matches!(state.names.at(at).1, Resolved::Defined { .. })
                        && state.names.owner(at).is_some_and(|o| (o as usize) < oi && member(o as usize))
                })
    };
    let private = |name: &[u8]| {
        let key = name_key(name);
        // An auto-import link's ledger (`State::pseudo`) roots names as
        // patches add them: none is private there, as when it was recorded.
        if state.pseudo.is_some() {
            return false;
        }
        // Copies other objects hold do not make it select anything.
        let at = state.names.search(key);
        if inert(state, key, at) || unoffered(state, key) {
            return true;
        }
        // Other objects that refer to it now: patches' references, and the
        // full link's users (`State::referencers`) not laid out again since.
        let patched = |user: u32| state.referenced.binary_search(&(PATCHED, user)).is_ok();
        let start = state.referenced.partition_point(|r| r.0 < key);
        if state.referenced[start..].iter().take_while(|r| r.0 == key).any(|r| r.1 as usize != oi) {
            return false;
        }
        let Ok(at) = at else {
            return true;
        };
        if state.names.owner(at) != Some(oi as u32) {
            return false;
        }
        if state.used.get(at / 64).is_some_and(|word| word >> (at % 64) & 1 == 0) {
            return true;
        }
        // More users than the table holds, or a root (an export, the entry):
        // not private, as the full link found.
        let Ok(row) = state.referencers.binary_search_by_key(&(at as u32), |row| row.0) else {
            return false;
        };
        let from = state.referencers[row].1 as usize;
        let to = state.referencers.get(row + 1).map_or(state.referencer_objects.len(), |next| next.1 as usize);
        (state.referencer_objects.get(from..to))
            .is_some_and(|users| users.iter().all(|&user| user as usize == oi || patched(user)))
    };
    namespace::dependencies_without(par, object, &imported, &private, skip)
}
/// Whether no reference fetches a member for the name (at `at` in `State::names`):
/// the full link found none refer to it undefined nor root it (`State::any_comdats`'
/// second plane), nor does an object a patch laid out since. The patch's new
/// ones change their objects' dependencies, or fetch nothing (`without_additions`).
fn inert(state: &State<'_>, key: u128, at: Result<usize, usize>) -> bool {
    let words = state.names.len().div_ceil(64);
    state.any_comdats.len() >= 2 * words
        && at.is_ok_and(|at| state.any_comdats[words + at / 64] >> (at % 64) & 1 == 1)
        && state.undefined.get(state.undefined.partition_point(|r| r.0 < key)).is_none_or(|r| r.0 != key)
}
/// Whether no archive offered the name when the full link recorded the
/// archives' names (`State::any_comdats`' third plane), and none has
/// changed its index since: its definitions and references fetch nothing.
fn unoffered(state: &State<'_>, key: u128) -> bool {
    let words = state.names.len().div_ceil(64);
    state.any_comdats.len() == 3 * words
        && state.updated_indexes.is_empty()
        && state.names.search(key).is_ok_and(|at| state.any_comdats[2 * words + at / 64] >> (at % 64) & 1 == 1)
}
