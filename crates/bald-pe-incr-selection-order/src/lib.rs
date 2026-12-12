#![forbid(unsafe_code)]
use bald_cache_codec::{Cursor, write_usize};
use bald_coff::CoffObject;
use bald_input_cache_state::CacheRead;
use bald_par::ParIteratorExt;
use bald_pe_incr_model::{ObjectState, Resolved};
use bald_pe_incr_namespace::{self as namespace, semantic};
use bald_pe_incr_record_types::Inputs;
use bald_pe_incr_roots::order::{Form, Order};
use bald_pe_incr_selection::Selected;
use bald_pe_incr_source_state::Pending;
use bald_pe_incr_state::state::{PATCHED, State, name_key};
use bald_relink_reason::{Cause, Decline};
use bald_relink_reuse::Session;
use bald_relink_state_map::{Tree, initial};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
mod small;
type Id = [u8; 16];
const MAGIC: &[u8] = b"PEORDERS";
fn indices(state: &State<'_>) -> Option<Vec<u32>> {
    state.objects.iter().enumerate().filter(|(_, o)| semantic(&o.name)).map(|(i, _)| u32::try_from(i).ok()).collect()
}
/// A changed namespace can only consume the selection order recorded in
/// physical owner order.
fn require_physical_order(state: &State<'_>) -> Result<(), String> {
    let physical = indices(state).ok_or("physical owner index overflows")?;
    let recorded = state.roots.as_ref().unwrap().selection_order.as_ref().unwrap().owners.as_deref();
    if recorded.is_some_and(|o| o != physical) {
        return Err("changed namespace cannot consume reordered selection".into());
    }
    Ok(())
}
fn encode(owners: &[u32]) -> Vec<u8> {
    let mut bytes = Vec::new();
    write_usize(&mut bytes, owners.len());
    for owner in owners {
        bytes.extend_from_slice(&owner.to_le_bytes());
    }
    bytes
}
fn decode(bytes: &[u8], state: &State<'_>) -> Option<Vec<u32>> {
    let mut c = Cursor::new(bytes);
    let owners = c.list::<4, _>(|c| Some(u32::from_le_bytes(c.array()?)))?;
    if !c.is_done() {
        return None;
    }
    let actual = indices(state)?;
    if owners.len() != actual.len() || owners.iter().copied().collect::<BTreeSet<_>>() != actual.into_iter().collect() {
        return None;
    }
    Some(owners)
}
#[inline]
pub fn record(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    states: &[ObjectState],
    names: &mut bald_pe_incr_names::Names<'static>,
    only_user: &(dyn Fn(&[u8], u32) -> bool + Sync),
    inert: &(dyn Fn(&[u8]) -> bool + Sync),
) -> Option<Box<Order>> {
    if inputs.archives.is_empty() {
        return None;
    }
    record_present(par, inputs, states, names, (only_user, inert))
}
/// Whether a name is an object's alone (`only_user`), or selects nothing
/// (`inert`): its definitions are then no selection dependency.
type Privacy<'a> = (&'a (dyn Fn(&[u8], u32) -> bool + Sync), &'a (dyn Fn(&[u8]) -> bool + Sync));
#[inline(never)]
fn record_present(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    states: &[ObjectState],
    names: &mut bald_pe_incr_names::Names<'static>,
    (only_user, inert): Privacy<'_>,
) -> Option<Box<Order>> {
    if inputs.options.gc_sections
        || inputs.options.icf.enabled()
        || !inputs.options.order.is_empty()
        || !inputs.options.call_graph_order.is_empty()
    {
        return None;
    }
    let session = inputs.options.replan.as_deref()?;
    let mut shared = namespace::shared::scopes(inputs.objects, names);
    // A complete positive witness already proves global uniqueness. Mark
    // those exact owner-tagged rows without rebuilding and sorting their union.
    let shared_marked = shared.is_some()
        && names.mark_owners_strong(|owner| inputs.objects.get(owner as usize).is_some_and(|o| semantic(&o.name)));
    if !shared_marked {
        shared = None;
    }
    let mut owners = Vec::new();
    let mut strong = Vec::new();
    let mut common = Vec::new();
    let mut order = Vec::new();
    let mut commutative = true;
    let mut native_order_independent = !inputs.options.auto_import;
    // Each object's facts are its own: work them out in parallel, then
    // consume them in object order.
    let semantic_objects: Vec<usize> =
        (0..inputs.objects.len()).filter(|&oi| semantic(&inputs.objects[oi].name)).collect();
    let parse = shared.is_none();
    // Without a PDB, the image GUID hashes the imports in selection order:
    // there an import reference stays a dependency.
    let guid_order = inputs.guid_imports.is_some() && inputs.options.pdb_path.is_none();
    let recorded = &*names;
    let imported = |key: u128| {
        !guid_order
            && inputs.importable.names.binary_search_by_key(&key, |e| e.0).is_ok()
            && !recorded.search(key).is_ok_and(|at| matches!(recorded.at(at).1, Resolved::Defined { .. }))
    };
    let fact = |par: &bald_par::Par, &oi: &usize| {
        let object = &inputs.objects[oi];
        let parsed = parse.then(|| namespace::parse(object));
        // A definition only its object knows: it owns the name and is
        // its only user (a COMDAT's definers use it too).
        // Not with auto-import, whose ledger roots names as patches add them.
        // Or one nothing refers to undefined nor roots (`inert`): its
        // definitions, this object's copy among them, select nothing.
        let private = |name: &[u8]| {
            !inputs.options.auto_import
                && (inert(name)
                    || recorded.search(name_key(name)).is_ok_and(|at| recorded.owner(at) == Some(oi as u32))
                        && only_user(name, oi as u32))
        };
        let member = |o: usize| inputs.objects.get(o).is_some_and(|o| o.name.ends_with(')'));
        let settled = |key: u128| {
            imported(key)
                || member(oi)
                    && recorded.search(key).is_ok_and(|at| {
                        matches!(recorded.at(at).1, Resolved::Defined { .. })
                            && recorded.owner(at).is_some_and(|o| (o as usize) < oi && member(o as usize))
                    })
        };
        (namespace::native_order_independent(object), namespace::dependencies(par, object, &settled, &private), parsed)
    };
    let facts: Vec<_> = par.iter(&semantic_objects).map_par(fact).collect();
    for (&oi, (native, dependencies, parsed)) in semantic_objects.iter().zip(facts) {
        native_order_independent &= native;
        let scope = match (parsed, &mut shared) {
            (Some(parsed), _) => parsed,
            (None, Some(scopes)) => scopes.get_mut(oi)?.take(),
            (None, None) => None,
        };
        let mut row = states.get(oi)?.digest.to_vec();
        if let Some(scope) = scope {
            if !shared_marked {
                strong.extend(scope.strong.into_iter().map(|key| (key, oi as u32)));
            }
            common.extend(scope.common);
            row.extend_from_slice(&scope.guard);
        } else {
            commutative = false;
            row.extend_from_slice(&[0; 16]);
        }
        row.extend_from_slice(&dependencies);
        owners.push((oi as u128, row));
        order.push(u32::try_from(oi).ok()?);
    }
    strong.sort_unstable();
    strong.dedup_by(|later, earlier| {
        if later.0 != earlier.0 {
            return false;
        }
        commutative = false;
        earlier.1 = later.1;
        true
    });
    common.sort_unstable();
    common.dedup();
    if common.iter().any(|key| strong.binary_search_by_key(key, |(key, _)| *key).is_ok()) {
        commutative = false;
    }
    let shared = shared_marked || names.mark_strong(strong.iter().map(|row| row.0));
    if shared_marked
        && let Some(inline) = small::record(
            inputs.options.incremental_generation,
            states.len(),
            &owners,
            &order,
            commutative,
            native_order_independent,
        )
    {
        return Some(Box::new(Order { form: Form::Inline(inline), owners: None }));
    }
    let strong_root = if shared {
        bald_relink_state_map::empty()
    } else {
        initial(session, strong.into_iter().map(|(key, owner)| (key, owner.to_le_bytes().to_vec())).collect())?
    };
    let root = initial(
        session,
        vec![
            (0, MAGIC.to_vec()),
            (1, inputs.options.incremental_generation.to_vec()),
            (2, initial(session, owners)?.to_vec()),
            (3, strong_root.to_vec()),
            (4, encode(&order)),
            (5, vec![1]),
            (6, vec![u8::from(commutative)]),
            (7, (states.len() as u64).to_le_bytes().to_vec()),
            (8, vec![u8::from(native_order_independent)]),
            (9, vec![u8::from(shared)]),
            (10, vec![u8::from(shared_marked)]),
        ],
    )?;
    Some(Box::new(Order { form: Form::Tree(root), owners: None }))
}
fn directory<'a>(session: &'a Session, root: Id, generation: Id) -> Option<Tree<'a>> {
    let tree = Tree::new(session, root)?;
    if tree.get(0)??.as_ref() != MAGIC || tree.get(1)??.as_ref() != generation {
        return None;
    }
    Some(tree)
}
fn id<const KEY: u128>(tree: &Tree<'_>) -> Option<Id> {
    tree.get(KEY)??.as_ref().try_into().ok()
}
/// Which form an active order takes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Active {
    Inline,
    Tree(Id),
}
#[inline(always)]
fn active(state: &State<'_>) -> Option<Active> {
    state.roots.as_ref()?.selection_order.as_ref().filter(|o| o.active()).map(|o| match o.form {
        Form::Inline(_) => Active::Inline,
        Form::Tree(root) => Active::Tree(root),
    })
}
fn archive<'a>(name: &'a str, state: &'a State<'_>) -> Option<&'a str> {
    state.archives.iter().find_map(|(path, _)| name.strip_prefix(path)?.starts_with('(').then_some(path.as_str()))
}
/// Whether a dirty owner retired, and whether every dirty owner's native
/// order is independent. Only dirty owners are inspected. The cold directory
/// authenticates the unchanged graph's absence of order-sensitive data/eager
/// effects.
fn dirty_owners(
    state: &State<'_>,
    objects: &[(usize, CoffObject<'_>)],
    needs_guid_order: bool,
) -> Result<(bool, bool), Decline> {
    let retired = objects.iter().any(|(oi, _)| state.objects[*oi].is_removed());
    if retired && needs_guid_order {
        return Err(Decline::because(
            Cause::ArchiveSelectionChanged,
            "archive selection dependencies changed: GUID owner retirement needs current selection",
        ));
    }
    let independent = objects
        .iter()
        .filter(|(oi, _)| semantic(&state.objects[*oi].name))
        .all(|(_, object)| namespace::order_independent_with(object, &state.archives));
    Ok((retired, independent))
}
/// Native append paths prove new CGU/member bytes and bindings. Only new
/// slots beyond the authenticated old owner ceiling may initialize rows.
/// Keep all old dependency checks: a missing historical row is an error.
fn admit_owner(
    state: &State<'_>,
    oi: usize,
    object: &CoffObject<'_>,
    digest: [u8; 16],
    ceiling: u64,
    needs_guid_order: bool,
) -> Result<(), String> {
    let new_cgu = state.objects[oi].is_unrecorded() && object.name.ends_with(".rcgu.o");
    let new_member = archive(&object.name, state).is_some() && state.objects[oi].digest == digest;
    if (oi as u64) < ceiling
        || !(new_cgu || new_member)
        || needs_guid_order
        || state.roots.as_ref().unwrap().selection_order.as_ref().unwrap().owners.is_some()
    {
        return Err("selected namespace owner is absent".into());
    }
    Ok(())
}
/// Load only when fresh selection or a deterministic GUID consumes order.
#[inline(always)]
pub fn begin(
    state: &mut State<'_>,
    cache: CacheRead<'_>,
    selected: Option<&Selected>,
    needs_guid_order: bool,
) -> Result<(), String> {
    if active(state).is_none() || (selected.is_none() && !needs_guid_order) {
        return Ok(());
    }
    begin_present(state, cache, selected, needs_guid_order)
}
#[inline(never)]
fn begin_present(
    state: &mut State<'_>,
    cache: CacheRead<'_>,
    selected: Option<&Selected>,
    needs_guid_order: bool,
) -> Result<(), String> {
    let Some(active) = active(state) else {
        return Ok(());
    };
    if selected.is_none() && !needs_guid_order {
        return Ok(());
    }
    let (prior, commutative) = match active {
        Active::Inline => small::prior(state).ok_or("inline selected order membership changed")?,
        Active::Tree(root) => {
            let session = Session::open_proven(cache, bald_relink_reuse::ReuseStore::Pe)
                .ok_or("selected order session is unavailable")?;
            let tree = directory(&session, root, state.generation).ok_or("selected order directory is unavailable")?;
            let prior = decode(&tree.get(4).flatten().ok_or("selected order is absent")?, state)
                .ok_or("selected order membership changed")?;
            (prior, tree.get(6).flatten().as_deref() == Some(&[1]))
        }
    };
    let owners = if let Some(selected) = selected {
        let names: BTreeMap<_, _> = state
            .objects
            .iter()
            .enumerate()
            .filter(|(_, o)| semantic(&o.name))
            .map(|(i, o)| (o.name.as_str(), i as u32))
            .collect();
        let mut current = selected
            .owner_names()
            .map(|name| names.get(name).copied())
            .collect::<Option<Vec<_>>>()
            .ok_or("selected member is new")?;
        // The linker adds its resource object after selection, in the place
        // the prior order has it.
        for (at, &owner) in prior.iter().enumerate() {
            if bald_pe_incr_selection::linker_made(&state.objects[owner as usize].name) && !current.contains(&owner) {
                current.insert(at.min(current.len()), owner);
            }
        }
        if current.len() != prior.len() || current.iter().copied().collect::<BTreeSet<_>>().len() != prior.len() {
            return Err("selected member membership changed".into());
        }
        if current != prior {
            if !commutative {
                return Err("selected namespace does not permit reordered members".into());
            }
            // Expansion still proves archive order and immutable opaque import/
            // bitcode records. With unique real definitions and coalesced
            // COMMONs, this real-member permutation cannot choose another DLL.
            for (&old, &new) in prior.iter().zip(&current).filter(|(a, b)| a != b) {
                let a = archive(&state.objects[old as usize].name, state);
                let b = archive(&state.objects[new as usize].name, state);
                if a.is_none() || a != b {
                    return Err("selected order crosses an archive boundary".into());
                }
            }
        }
        current
    } else {
        prior
    };
    state.roots.as_mut().unwrap().selection_order.as_mut().unwrap().owners = Some(owners.into_boxed_slice());
    Ok(())
}
/// Whether the changed objects alone show that [`prepare`] will ask for a
/// current selection, before the patch pulls members it would not use: a
/// changed owner's declarations differ from its recorded ones, and a changed
/// owner's selection is not native-order-independent. The members a patch
/// pulls are dirty owners too, which can make independence no likelier.
pub fn stale(
    par: &bald_par::Par,
    state: &State<'_>,
    objects: &[(usize, CoffObject<'_>)],
    cache: CacheRead<'_>,
    proven: bool,
    guid_order: bool,
) -> bool {
    let Some(active) = active(state).filter(|_| !proven) else {
        return false;
    };
    let owners: Vec<_> = objects.iter().filter(|(oi, _)| semantic(&state.objects[*oi].name)).collect();
    if owners.iter().all(|(_, object)| namespace::order_independent_with(object, &state.archives)) {
        return false;
    }
    let session = matches!(active, Active::Tree(_))
        .then(|| Session::open_proven(cache, bald_relink_reuse::ReuseStore::Pe))
        .flatten();
    let rows = session.as_deref().and_then(|session| match active {
        Active::Tree(root) => Tree::new(session, id::<2>(&directory(session, root, state.generation)?)?),
        Active::Inline => None,
    });
    owners.into_iter().any(|(oi, object)| {
        let recorded: Option<Vec<u8>> = match active {
            Active::Inline => small::row(state, *oi as u32).map(|row| row.to_vec()),
            Active::Tree(_) => rows.as_ref().and_then(|rows| rows.get(*oi as u128)).flatten().map(|r| r.to_vec()),
        };
        recorded.is_some_and(|row| {
            row.len() == 48
                && row[..16] == state.objects[*oi].digest
                && !same_dependencies(par, state, *oi, object, &row[32..], guid_order)
        })
    })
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
fn same_dependencies(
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
fn dependencies(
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
fn without_additions(
    par: &bald_par::Par,
    state: &State<'_>,
    oi: usize,
    object: &CoffObject<'_>,
    guid_order: bool,
) -> [u8; 16] {
    let member = |o: usize| state.objects.get(o).is_some_and(|o| o.name.ends_with(')'));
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
    // in image order, as the full link recorded it (`require_physical_order`);
    // command-line objects do not (a library read before them loads first).
    let physical = state.roots.as_ref().and_then(|r| r.selection_order.as_ref()).is_some()
        && require_physical_order(state).is_ok();
    let member = |o: usize| state.objects.get(o).is_some_and(|o| o.name.ends_with(')'));
    let imported = |key| {
        !guid_order && imports(state, key)
            || physical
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
        if inert(state, key, at) {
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
    state.any_comdats.len() == 2 * words
        && at.is_ok_and(|at| state.any_comdats[words + at / 64] >> (at % 64) & 1 == 1)
        && state.undefined.get(state.undefined.partition_point(|r| r.0 < key)).is_none_or(|r| r.0 != key)
}
/// Validate only dirty namespaces. Shared Pending preserves COMMON source facts.
#[inline(always)]
pub fn prepare(
    par: &bald_par::Par,
    state: &mut State<'_>,
    objects: &[(usize, CoffObject<'_>)],
    cache: CacheRead<'_>,
    selection_proven: bool,
    needs_guid_order: bool,
    pending: &mut Option<Pending>,
) -> Result<(), Decline> {
    // Placement refuses a changed object whose DWARF the image keeps. Say so
    // first: a changed selection would instead retry after extraction, only
    // to be refused the same way.
    if let Some(name) =
        objects.iter().find_map(|(oi, object)| kept_dwarf(state, *oi, object).then_some(object.name.as_str()))
    {
        return Err(format!("{name} has DWARF sections a patch would not rewrite").into());
    }
    if active(state).is_none() {
        return Ok(());
    }
    if active(state) == Some(Active::Inline)
        && small::prepare(par, state, objects, cache, selection_proven, needs_guid_order, pending)?
    {
        return Ok(());
    }
    prepare_present(par, state, objects, cache, selection_proven, needs_guid_order, pending)
}

/// Validate the changed owner's namespace and encode the witness shared by
/// inline and tree-backed order proofs.
#[inline(always)]
#[expect(clippy::too_many_arguments, reason = "the parallel-work token beside the owner's facts")]
fn owner_witness(
    par: &bald_par::Par,
    (state, guid_order, oi): (&State<'_>, bool, usize),
    object: &CoffObject<'_>,
    previous: Option<&[u8; 48]>,
    digest: Id,
    selection_current: bool,
    scope_guard: impl FnOnce(&namespace::Namespace) -> Option<Id>,
    has_strong: impl FnMut(&u128) -> bool,
) -> Result<([u8; 48], bool), Decline> {
    let dependencies = dependencies(par, state, oi, object, guid_order);
    if previous
        .is_some_and(|p| p[32..] != dependencies && p[32..] != without_additions(par, state, oi, object, guid_order))
        && !selection_current
    {
        return Err(Decline::because(Cause::ArchiveSelectionChanged, "archive selection dependencies changed"));
    }
    let mut guard = [0; 16];
    let valid = if let Some(scope) = namespace::parse(object) {
        let current = scope_guard(&scope);
        guard = current.unwrap_or([0; 16]);
        current.is_some() && previous.is_none_or(|p| p[16..32] == guard) && !scope.common.iter().any(has_strong)
    } else {
        false
    };
    let mut row = [0; 48];
    row[..16].copy_from_slice(&digest);
    row[16..32].copy_from_slice(&guard);
    row[32..].copy_from_slice(&dependencies);
    Ok((row, valid))
}

#[inline(never)]
fn prepare_present(
    par: &bald_par::Par,
    state: &mut State<'_>,
    objects: &[(usize, CoffObject<'_>)],
    cache: CacheRead<'_>,
    selection_proven: bool,
    needs_guid_order: bool,
    pending: &mut Option<Pending>,
) -> Result<(), Decline> {
    let Some(active) = active(state) else {
        return Ok(());
    };
    let session = Pending::ensure(cache, pending).ok_or("selected order publication session is unavailable")?;
    let Active::Tree(root) = active else {
        return Err("selected order directory is unavailable".into());
    };
    let mut tree = directory(&session, root, state.generation).ok_or("selected order directory is unavailable")?;
    let mut owners = Tree::new(&session, id::<2>(&tree).ok_or("selected owners root is absent")?)
        .ok_or("selected owners are absent")?;
    let strong_root = id::<3>(&tree).ok_or("selected definitions root is absent")?;
    let strong = match tree.get(9).flatten().as_deref() {
        Some([1]) if strong_root == bald_relink_state_map::empty() => None,
        Some([0]) => Some(Tree::new(&session, strong_root).ok_or("selected definitions are absent")?),
        _ => return Err("selected definitions mode is invalid".into()),
    };
    let counts = match tree.get(10).flatten().as_deref() {
        Some([1]) if strong.is_none() => true,
        Some([0]) => false,
        _ => return Err("selected namespace witness mode is invalid".into()),
    };
    let (retired, independent) = dirty_owners(state, objects, needs_guid_order)?;
    let native_selection = !needs_guid_order && independent && tree.get(8).flatten().as_deref() == Some(&[1]);
    let mut valid = tree.get(6).flatten().as_deref() == Some(&[1]) && !retired;
    let mut born = false;
    for (oi, object) in objects.iter().filter(|(oi, _)| semantic(&state.objects[*oi].name)) {
        let digest = bald_pe_write_plan::coff_content_digest(object);
        let previous = owners.get(*oi as u128).ok_or("selected owner lookup failed")?;
        let previous = previous
            .as_deref()
            .map(|row| <&[u8; 48]>::try_from(row).map_err(|_| "selected namespace owner is stale"))
            .transpose()?;
        if let Some(previous) = previous {
            if previous[..16] != state.objects[*oi].digest {
                return Err("selected namespace owner is stale".into());
            }
        } else {
            let ceiling = tree
                .get(7)
                .flatten()
                .and_then(|v| Some(u64::from_le_bytes(v.as_ref().try_into().ok()?)))
                .ok_or("selected owner ceiling is absent")?;
            admit_owner(state, *oi, object, digest, ceiling, needs_guid_order)?;
            born = true;
            valid = false;
        }
        let (row, witnessed) = owner_witness(
            par,
            (state, needs_guid_order, *oi),
            object,
            previous,
            digest,
            selection_proven || native_selection,
            |scope| {
                if counts {
                    namespace::shared::guard(object, scope, &state.names, *oi as u32)
                } else {
                    Some(scope.guard)
                }
            },
            |key| {
                strong
                    .as_ref()
                    .map_or_else(|| state.names.strong(*key), |strong| strong.get(*key).is_none_or(|row| row.is_some()))
            },
        )?;
        valid &= witnessed;
        owners.set(*oi as u128, Some(&row)).ok_or("selected owner publication failed")?;
    }
    if !valid {
        // Keep dependency tracking when an identity-order graph leaves the
        // commutative scope. Future edits still require current selection when
        // their external declarations change.
        if tree.get(5).flatten().as_deref() != Some(&[1]) {
            return Err("changed namespace needs a current order proof".into());
        }
        require_physical_order(state)?;
        tree.set(6, Some(&[0])).ok_or("selected dependency mode publication failed")?;
    }
    if born || retired {
        // Without an image-input GUID consumer, preserve the current physical
        // membership and selection-only mode. A later
        // permutation still needs a complete commutative namespace proof.
        let physical = indices(state).ok_or("physical owner index overflows")?;
        tree.set(4, Some(&encode(&physical))).ok_or("selected membership publication failed")?;
        tree.set(7, Some(&(state.objects.len() as u64).to_le_bytes()))
            .ok_or("selected owner ceiling publication failed")?;
    }
    if !independent {
        tree.set(8, Some(&[0])).ok_or("native selection scope publication failed")?;
    }
    tree.set(2, Some(&owners.root())).ok_or("selected owner directory publication failed")?;
    if let Some(order) = state.roots.as_ref().unwrap().selection_order.as_ref().unwrap().owners.as_deref() {
        tree.set(4, Some(&encode(order))).ok_or("selected order publication failed")?;
        let physical = indices(state).ok_or("physical owner index overflows")?;
        tree.set(5, Some(&[u8::from(order == physical.as_slice())]))
            .ok_or("selected order identity publication failed")?;
    }
    state.roots.as_mut().unwrap().selection_order.as_mut().unwrap().form = Form::Tree(tree.root());
    Ok(())
}

/// `bald_pe_incr_place::place`'s DWARF refusal: a patch leaves kept DWARF out.
fn kept_dwarf(state: &State<'_>, oi: usize, object: &CoffObject<'_>) -> bool {
    let dwarf = |name: &[u8]| bald_coff_types::section_family::is_dwarf(name);
    state.objects.get(oi).and_then(|o| o.detail.as_ref()).is_some_and(|detail| {
        detail.sections.iter().any(|s| dwarf(&state.outputs[s.out as usize].name))
            || state.outputs.iter().any(|o| dwarf(&o.name))
                && (0..object.sections.len()).any(|si| dwarf(object.section_name_at(si)))
    })
}
