//! Archive members a full link would no longer pull in. A patch keeps
//! every member the image holds, which is harmless for code and data
//! nothing reaches; but a full link without the member also lacks its
//! exports and other directives, its static initializers and its TLS
//! callbacks, so a patch must not keep one that has them.
use bald_coff::CoffObject;
use bald_pe_incr_model::{FIXED_RUN, Resolved};
use bald_pe_incr_refs::policy::refers;
use bald_pe_incr_state::state::{PATCHED, State, name_key};
use rustc_hash::FxHashSet;

/// Return imports to retire only after checking the patch can keep its archive members.
/// Why the patch must link in full: a name only the patch's objects
/// referred to, which they no longer refer to, is an archive member's,
/// and some member of the image has effects beyond its code and data
/// (any member may be the one that alone pulls such a member in).
pub fn dropped(
    par: &bald_par::Par,
    state: &State,
    objects: &[(usize, CoffObject<'_>)],
    managed_import: impl Fn(u128) -> bool,
) -> Result<FxHashSet<u32>, String> {
    let mut retiring = FxHashSet::default();
    let mut in_patch = vec![0u64; state.objects.len().div_ceil(64)];
    for &(index, _) in objects {
        if let Some(word) = in_patch.get_mut(index / 64) {
            *word |= 1 << (index % 64);
        }
    }
    let patched = |object: u32| in_patch.get(object as usize / 64).is_some_and(|word| word >> (object % 64) & 1 == 1);
    // What an object the patch or an earlier one laid out refers to is in
    // `referenced` (`outside`), not the full link's record.
    let gone = |object: u32| patched(object) || state.superseded(object);
    // The names patched objects referred to: those the full link recorded
    // few referrers for (one pass, as the patch's objects are few), and
    // those patches recorded since.
    // The full link's whole table, scanned in parallel, in order.
    use bald_par::ParIteratorExt;
    use rayon::prelude::*;
    let (mut candidates, now): (Vec<usize>, FxHashSet<u128>) = {
        let candidates = par
            .iter(&state.referencer_objects)
            .enumerate()
            .filter(|&(_, &object)| patched(object))
            .map(|(at, _)| state.referencers.partition_point(|r| r.1 as usize <= at) - 1)
            .collect();
        let now = par
            .iter(objects)
            .map_par(|par, (_, object)| {
                par.iter(&object.symbols)
                    .filter(|s| {
                        (s.section_number == 0 && s.storage_class != bald_coff_types::IMAGE_SYM_CLASS_STATIC)
                            || refers(object, s)
                    })
                    .map(|s| name_key(object.symbol_name(s)))
            })
            .flatten()
            .collect();
        (candidates, now)
    };
    candidates.dedup();
    let mut keys: Vec<u128> =
        candidates.iter().map(|&entry| state.names.at(state.referencers[entry].0 as usize).0).collect();
    keys.extend((state.referenced.iter()).filter(|r| patched(r.1) && r.0 != PATCHED).map(|r| r.0));
    let outside = |key: u128| {
        let start = state.referenced.partition_point(|r| r.0 < key);
        (state.referenced[start..].iter()).take_while(|r| r.0 == key).any(|r| !patched(r.1))
    };
    // Whether a patched object referred to the name before, as an earlier
    // patch recorded.
    let referred = |key: u128| {
        let start = state.referenced.partition_point(|r| r.0 < key);
        (state.referenced[start..].iter()).take_while(|r| r.0 == key).any(|r| patched(r.1))
    };
    // A member that exports what it defines: its own exports make its names
    // roots, so only its recorded users, and the objects patches laid out,
    // say whether a full link pulls it.
    for (object, names, users) in &state.exporters {
        let Some(users) = users else { continue };
        if (users.iter().any(|&user| patched(user)) || names.iter().any(|&key| referred(key)))
            && users.iter().all(|&user| gone(user))
            && !names.iter().any(|&key| now.contains(&key) || outside(key))
        {
            return Err(format!(
                "{} would no longer be pulled in, nor its exports made",
                state.objects[*object as usize].name
            ));
        }
    }
    if keys.is_empty() {
        return Ok(retiring);
    }
    let member = |index: usize| {
        if !state.objects[index].is_member() {
            return false;
        }
        let name = &state.objects[index].name;
        state.archives.iter().any(|(path, _)| {
            name.strip_prefix(path.as_str()).is_some_and(|rest| rest.starts_with('(') && rest.ends_with(')'))
        })
    };
    let unreferenced = |key: u128| {
        if now.contains(&key) || outside(key) {
            return false;
        }
        let Ok(at) = state.names.search(key) else {
            return true;
        };
        let used = (state.used.get(at / 64)).is_none_or(|word| word >> (at % 64) & 1 == 1);
        match state.referencers.binary_search_by_key(&(at as u32), |r| r.0) {
            Ok(i) => {
                let end = (state.referencers.get(i + 1)).map_or(state.referencer_objects.len(), |next| next.1 as usize);
                state.referencer_objects[state.referencers[i].1 as usize..end].iter().all(|&object| gone(object))
            }
            // Many users, or a root: still used.
            Err(_) => !used,
        }
    };
    // Retire individual imports, but rebuild when the set of DLLs
    // loaded (and hence initialized) by the executable changes.
    let local = |key: u128| bald_pe_incr_model::LocalImportOwner::is_local(&state.local_imports, key);
    // The imports still referred to, by spec, and the DLLs they load.
    let live = std::cell::OnceCell::new();
    let live = || {
        live.get_or_init(|| {
            let specs: FxHashSet<u32> = (state.importable.entries())
                .filter(|(key, _)| !unreferenced(*key))
                .map(|(_, entry)| entry.spec())
                .collect();
            let dlls: FxHashSet<Vec<u8>> = (specs.iter())
                .filter_map(|&spec| state.importable.specs.get(spec as usize))
                .map(|spec| spec.dll.to_ascii_lowercase())
                .collect();
            (specs, dlls)
        })
    };
    let retired = keys.iter().find_map(|&key| {
        let local = local(key);
        if !(matches!(state.resolve_key(key), Some(Resolved::Address(_))) || local)
            || !unreferenced(key)
            || managed_import(key)
        {
            return None;
        }
        if local {
            return Some("a local import would no longer be referenced");
        }
        // A function thunk and its __imp_ cell name the same loader import.
        // Changing how a source calls it does not retire that import.
        let alias = state
            .importable
            .names
            .binary_search_by_key(&key, |entry| entry.0)
            .ok()
            .map(|at| state.importable.entry(at).spec());
        let Some(spec) = alias else {
            return Some("an import would no longer be referenced");
        };
        let (specs, dlls) = live();
        let loaded = (state.importable.specs.get(spec as usize))
            .is_some_and(|spec| dlls.contains(&spec.dll.to_ascii_lowercase()));
        if specs.contains(&spec) {
            return None;
        }
        retiring.insert(spec);
        (!loaded).then_some("the last import from a DLL would no longer be referenced")
    });
    if let Some(reason) = retired {
        return Err(reason.into());
    }
    // Whether the name's definer was its only user: a member's own use,
    // such as of a string literal's COMDAT, never pulled the member in.
    let self_only = |key: u128, owner: u32| {
        let start = state.referenced.partition_point(|r| r.0 < key);
        let patched_users = (state.referenced[start..].iter()).take_while(|r| r.0 == key).map(|r| r.1);
        let full_link_users = state.names.search(key).ok().map(|at| {
            match state.referencers.binary_search_by_key(&(at as u32), |r| r.0) {
                Ok(i) => {
                    let end =
                        (state.referencers.get(i + 1)).map_or(state.referencer_objects.len(), |next| next.1 as usize);
                    Some(state.referencer_objects[state.referencers[i].1 as usize..end].to_vec())
                }
                // Many users or a root, or the full link's users are unknown.
                Err(_) => None,
            }
        });
        let Some(Some(full_link_users)) = full_link_users.or(Some(Some(Vec::new()))) else {
            return false;
        };
        full_link_users
            .into_iter()
            .filter(|&user| !state.superseded(user))
            .chain(patched_users)
            .all(|user| user == owner)
    };
    // A member the patch rebuilds is still pulled in while something else
    // refers to a plain definition it now makes: the archive's index names
    // it, so a full link selects the member for that reference whatever
    // became of the name it no longer has (a COMDAT that every object
    // holding a copy renamed, as a version string with the commit is).
    let still_pulled = |owner: usize| {
        objects.iter().filter(|(index, _)| *index == owner).any(|(_, object)| {
            object.symbols.iter().any(|s| {
                s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                    && s.section_number > 0
                    && !refers(object, s)
                    && !unreferenced(name_key(object.symbol_name(s)))
            })
        })
    };
    // Most names something else still refers to; only the rest need their
    // definer looked up.
    let owners: Vec<usize> = keys
        .into_iter()
        .filter_map(|key| {
            if !unreferenced(key) {
                return None;
            }
            let Some(Resolved::Defined { rva, .. }) = state.resolve_key(key) else {
                return None;
            };
            let owner = state.owner_of(rva)?;
            (member(owner) && !self_only(key, owner as u32) && !still_pulled(owner)).then_some(owner)
        })
        .collect();
    let Some(&first) = owners.first() else {
        return Ok(retiring);
    };
    let effects = |index: usize| {
        let object = &state.objects[index];
        object.has_directives
            || object.ranges.iter().any(|r| r.0 & FIXED_RUN != 0)
            || object.detail.iter().flat_map(|d| &d.sections).any(|s| bald_pe_incr_model::keys::fixed_position(&s.key))
    };
    // The members a full link may then leave out: these, and what only they
    // pulled in, as far as the full link's few-referrer record and the
    // patches since say. A name with many users, or a root, stays.
    let closure = dropped_closure(state, owners, &now, (&patched, &gone), &member);
    let decline = closure.is_none_or(|members| members.into_iter().any(|index| effects(index as usize)));
    if decline {
        return Err(format!(
            "{} may no longer be needed, and a member's directives, initializers or TLS callbacks would go with it",
            state.objects[first].name
        ));
    }
    Ok(retiring)
}

/// Over-approximate the members a full link would no longer pull in once
/// `owners` go: each name one of them refers to that nothing else still
/// refers to brings its defining member with it. `None` past 64 members,
/// to bound the search.
fn dropped_closure(
    state: &State,
    owners: Vec<usize>,
    now: &FxHashSet<u128>,
    seen: (&dyn Fn(u32) -> bool, &dyn Fn(u32) -> bool),
    member: &dyn Fn(usize) -> bool,
) -> Option<FxHashSet<u32>> {
    let mut dropped: FxHashSet<u32> = owners.iter().map(|&owner| owner as u32).collect();
    let mut queue: Vec<u32> = dropped.iter().copied().collect();
    while let Some(object) = queue.pop() {
        // Its references: the full link's record, and an earlier patch's.
        let mut keys: Vec<u128> = Vec::new();
        for (i, &(name, start)) in state.referencers.iter().enumerate() {
            let end = state.referencers.get(i + 1).map_or(state.referencer_objects.len(), |next| next.1 as usize);
            if state.referencer_objects[start as usize..end].contains(&object) {
                keys.push(state.names.at(name as usize).0);
            }
        }
        keys.extend(state.referenced.iter().filter(|r| r.1 == object && r.0 != PATCHED).map(|r| r.0));
        for key in keys {
            if now.contains(&key) || !unreferenced_without(state, key, seen, &dropped) {
                continue;
            }
            let Some(Resolved::Defined { rva, .. }) = state.resolve_key(key) else { continue };
            let Some(definer) = state.owner_of(rva) else { continue };
            if member(definer) && dropped.insert(definer as u32) {
                if dropped.len() > 64 {
                    return None;
                }
                queue.push(definer as u32);
            }
        }
    }
    Some(dropped)
}

/// Whether nothing refers to `key` but `dropped` members and, as `seen`
/// says, objects the patch lays out again (`patched`), which a patch's
/// record of references stands for, or those and superseded ones (`gone`),
/// which the full link's does.
fn unreferenced_without(
    state: &State,
    key: u128,
    (patched, gone): (&dyn Fn(u32) -> bool, &dyn Fn(u32) -> bool),
    dropped: &FxHashSet<u32>,
) -> bool {
    let start = state.referenced.partition_point(|r| r.0 < key);
    if (state.referenced[start..].iter()).take_while(|r| r.0 == key).any(|r| !patched(r.1) && !dropped.contains(&r.1)) {
        return false;
    }
    let Ok(at) = state.names.search(key) else {
        return true;
    };
    match state.referencers.binary_search_by_key(&(at as u32), |r| r.0) {
        Ok(i) => {
            let end = (state.referencers.get(i + 1)).map_or(state.referencer_objects.len(), |next| next.1 as usize);
            state.referencer_objects[state.referencers[i].1 as usize..end]
                .iter()
                .all(|&object| gone(object) || dropped.contains(&object))
        }
        // Many users, or a root: still used, unless nothing uses it.
        Err(_) => (state.used.get(at / 64)).is_some_and(|word| word >> (at % 64) & 1 == 0),
    }
}
