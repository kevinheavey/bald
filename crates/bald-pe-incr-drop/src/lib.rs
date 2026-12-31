//! Archive members, and objects between `/start-lib` and `/end-lib`, that
//! a full link would no longer pull in. A patch keeps
//! every member the image holds, which is harmless for code and data
//! nothing reaches; but a full link without the member also lacks its
//! exports and other directives, its static initializers, its TLS
//! callbacks and the warnings about it, so a patch must not keep one that has them.
mod unreached;
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL;
use bald_pe_incr_model::{FIXED_RUN, ObjectOrigin, Resolved};
use bald_pe_incr_refs::policy::refers;
use bald_pe_incr_state::state::{Exporters, PATCHED, State, name_key};
use rustc_hash::{FxHashMap, FxHashSet};

/// Return imports to retire only after checking the patch can keep its archive members.
/// Why the patch must link in full: a name only the patch's objects
/// referred to, which they no longer refer to, is an archive member's,
/// or one of the members `gave_up`, which lost a name, has no other that
/// loads it, and some member of the image has effects beyond its code and
/// data (any member may be the one that alone pulls such a member in).
pub fn dropped(
    par: &bald_par::Par,
    (state, cache): (&State, bald_input_cache_state::CacheRead<'_>),
    objects: &[(usize, CoffObject<'_>)],
    gave_up: &[usize],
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
    // A weak reference loads no archive member, so it is no reason to keep
    // one, or an import, that it resolved to.
    let weak = |object: u32, key: u128| state.kept_aliases.binary_search(&(object, key)).is_ok();
    // The names patched objects referred to: those the full link recorded
    // few referrers for (one pass, as the patch's objects are few), and
    // those patches recorded since.
    // The full link's whole table, scanned in parallel, in order.
    use bald_par::ParIteratorExt;
    use rayon::prelude::*;
    let (mut candidates, now): (Vec<(usize, u32)>, FxHashSet<u128>) = {
        let candidates = par
            .iter(&state.referencer_objects)
            .enumerate()
            .filter(|&(_, &object)| patched(object))
            .map(|(at, &object)| (state.referencers.partition_point(|r| r.1 as usize <= at) - 1, object))
            .filter(|&(entry, object)| !weak(object, state.names.at(state.referencers[entry].0 as usize).0))
            .collect();
        let now = par
            .iter(objects)
            .map_par(|par, (index, object)| {
                object
                    .symbols
                    .par_iter(par)
                    .filter(|s| {
                        (s.section_number == 0 && s.storage_class != bald_coff_types::IMAGE_SYM_CLASS_STATIC)
                            || refers(object, s)
                    })
                    .map(|s| (s.storage_class, name_key(object.symbol_name(&s))))
                    .filter(|&(class, key)| class != IMAGE_SYM_CLASS_WEAK_EXTERNAL || !weak(*index as u32, key))
                    .map(|(_, key)| key)
            })
            .flatten()
            .collect();
        (candidates, now)
    };
    // By name and the object that referred to it, to see below which do no more.
    let named = |&(entry, _): &(usize, u32)| state.names.at(state.referencers[entry].0 as usize).0;
    let before: Vec<(u128, u32)> = match &state.collected {
        Some(table) => (candidates.iter().map(|candidate| (named(candidate), candidate.1)))
            .chain(state.referenced.iter().copied().filter(|r| patched(r.1) && r.0 != PATCHED && !weak(r.1, r.0)))
            .chain(table.uses(patched, |object| state.superseded(object)))
            .collect(),
        None => Vec::new(),
    };
    candidates.dedup_by_key(|candidate| candidate.0);
    let mut keys: Vec<u128> = candidates.iter().map(named).collect();
    keys.extend((state.referenced.iter()).filter(|r| patched(r.1) && r.0 != PATCHED && !weak(r.1, r.0)).map(|r| r.0));
    // The full link counts a name with a weak alias as a root, so the few
    // referrers above leave it out.
    let bound: FxHashSet<u128> = weakly_bound(state).collect();
    keys.extend(bound.into_iter().filter(|&key| strongly_used(state, key, &|object| !patched(object))));
    let outside = |key: u128| {
        let start = state.referenced.partition_point(|r| r.0 < key);
        (state.referenced[start..].iter()).take_while(|r| r.0 == key).any(|r| !patched(r.1) && !weak(r.1, key))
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
    if let Some(object) =
        left_out(&state.exporters, (patched, gone), referred, |key| now.contains(&key) || outside(key))
    {
        return Err(format!(
            "{} would no longer be pulled in, nor its exports made",
            state.objects[object as usize].name
        ));
    }
    // Section GC left some definitions out: the image has no name for them,
    // but a reference from code it left out loads their members all the same.
    let superseded = |object: u32| state.superseded(object);
    let left: Vec<u32> = state.collected.as_ref().map_or_else(Vec::new, |table| {
        (table.referred(patched, superseded).into_iter())
            .filter(|&key| !now.contains(&key) && !table.used(key, patched, superseded))
            .filter_map(|key| Some(table.row(key)?.owner))
            .collect()
    });
    if keys.is_empty() && gave_up.is_empty() && left.is_empty() && before.is_empty() {
        return Ok(retiring);
    }
    let member = |index: usize| {
        match state.objects[index].origin {
            ObjectOrigin::Loose => return false,
            ObjectOrigin::LazyObject => return true,
            ObjectOrigin::ArchiveMember => {}
        }
        let name = &state.objects[index].name;
        state.archives.iter().any(|(path, _)| {
            name.strip_prefix(path.as_str()).is_some_and(|rest| rest.starts_with('(') && rest.ends_with(')'))
        })
    };
    // Commons that gave way to a member's definition, and stand again in a full
    // link without the member. A common asks for no member: a reference that goes
    // may be what loaded it, whatever else refers to the name.
    let stood_in: Vec<(u128, usize)> = (bald_pe_incr_absolute::common_names(state, cache).into_iter())
        .filter_map(|key| {
            let Some(Resolved::Defined { rva, .. }) = state.resolve_key(key) else {
                return None;
            };
            state.owner_of(rva).filter(|&owner| member(owner)).map(|owner| (key, owner))
        })
        .collect();
    let common_returns = |owner: usize| {
        Err(format!(
            "{} may no longer be needed, and an object has a common of a name it defines",
            state.objects[owner].name
        ))
    };
    // Which of them each patched object refers to now.
    let stood: FxHashSet<u128> = stood_in.iter().map(|&(key, _)| key).collect();
    let mut referring: FxHashSet<(u32, u128)> = FxHashSet::default();
    for (index, object) in objects.iter().filter(|_| !stood.is_empty()) {
        let undefined = object.symbols.iter().filter(|s| s.section_number == 0);
        let names = undefined.map(|s| name_key(object.symbol_name(&s))).filter(|key| stood.contains(key));
        referring.extend(names.map(|key| (*index as u32, key)));
    }
    for &(key, owner) in &stood_in {
        let users = bald_pe_incr_live_users::users(state, key).map(|users| users.objects);
        let left = |user: u32| user as usize != owner && patched(user) && !referring.contains(&(user, key));
        if users.is_none_or(|users| users.into_iter().any(left)) {
            return common_returns(owner);
        }
    }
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
                state.referencer_objects[state.referencers[i].1 as usize..end]
                    .iter()
                    .all(|&object| gone(object) || weak(object, key))
            }
            // Many users, or a root: still used, unless only weakly.
            Err(_) => !used || is_weakly_bound(state, key) && !strongly_used(state, key, &gone),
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
        if !(matches!(state.resolve_key(key), Some(Resolved::Address(_))) || local) || !unreferenced(key) {
            return None;
        }
        // GNU ld prefers a direct DLL's function to a weak definition only
        // while something refers to its plain name strongly.
        if is_weakly_bound(state, key) {
            return Some("a weak definition may replace an import that is no longer strongly referenced");
        }
        if managed_import(key) {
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
        if weakly_bound(state).any(|key| {
            let names = &state.importable.names;
            names.binary_search_by_key(&key, |entry| entry.0).is_ok_and(|at| state.importable.entry(at).spec() == spec)
        }) {
            return Some("an import a weak reference resolves to would no longer be loaded");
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
                    && !refers(object, &s)
                    && !unreferenced(name_key(object.symbol_name(&s)))
            })
        })
    };
    // What each patched object refers to now. Its copies of a COMDAT are left
    // out: those load nothing.
    let undefined = std::cell::OnceCell::new();
    let undefined = || {
        undefined.get_or_init(|| {
            let of = |(index, object): &(usize, CoffObject<'_>)| -> Vec<(u128, u32)> {
                (object.symbols.iter())
                    .filter(|s| s.section_number == 0 && s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL)
                    .map(|s| (name_key(object.symbol_name(&s)), *index as u32))
                    .collect()
            };
            let mut keys: Vec<_> = par.iter(objects).flat_map_iter(of).collect();
            par.sort_unstable(&mut keys);
            keys
        })
    };
    let asked = |key: u128, without: &FxHashSet<u32>| {
        let undefined = undefined();
        let users = &undefined[undefined.partition_point(|user| user.0 < key)..];
        users.iter().take_while(|user| user.0 == key).any(|user| !without.contains(&user.1))
    };
    // Which of the members `candidates` another object loads, by a name they
    // have now. One pass over the names in use serves them all.
    let loaded = |candidates: &FxHashSet<usize>| {
        let mut loaded = FxHashSet::default();
        if candidates.is_empty() {
            return loaded;
        }
        let wanted = |owner: u32| candidates.contains(&(owner as usize));
        if let Some(table) = &state.collected {
            for (key, row) in table.owned(wanted) {
                let without = FxHashSet::from_iter([row.owner]);
                if !loaded.contains(&(row.owner as usize))
                    && (asked(key, &without) || table.used(key, patched, superseded))
                {
                    loaded.insert(row.owner as usize);
                }
            }
        }
        for (index, object) in objects.iter().filter(|(index, _)| candidates.contains(index)) {
            let without = FxHashSet::from_iter([*index as u32]);
            let used = |s: bald_coff_types::Symbol| {
                let key = name_key(object.symbol_name(&s));
                asked(key, &without) || !unreferenced_without(state, key, (&patched, &gone), &without)
            };
            if !loaded.contains(index)
                && (object.symbols.iter())
                    .filter(|s| s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && s.section_number != 0)
                    .any(used)
            {
                loaded.insert(*index);
            }
        }
        // Of the other members' names, one in use has a user in the full
        // link's record, or in an object laid out since or now.
        let recorded = (state.used.iter().enumerate().filter(|(_, word)| **word != 0))
            .flat_map(|(at, &word)| (0..64).filter(move |bit| word >> bit & 1 != 0).map(move |bit| at * 64 + bit))
            .filter_map(|at| Some((state.names.get(at)?.0, state.names.owner(at))))
            .filter(|&(key, owner)| owner.is_none_or(wanted) || state.added.contains(key))
            .map(|(key, _)| key);
        let since = state.referenced.iter().filter(|user| user.0 != PATCHED).chain(undefined()).map(|user| user.0);
        for key in recorded.chain(since) {
            let Some(Resolved::Defined { rva, .. }) = state.resolve_key(key) else { continue };
            let open = |&at: &usize| candidates.contains(&at) && !patched(at as u32) && !loaded.contains(&at);
            let Some(owner) = state.owner_of(rva).filter(open) else { continue };
            let without = FxHashSet::from_iter([owner as u32]);
            if asked(key, &without) || !unreferenced_without(state, key, (&patched, &gone), &without) {
                loaded.insert(owner);
            }
        }
        loaded
    };
    // An `__imp_X` binds to the image's own X only while something else loads
    // the member that defines X, which the state does not name. (A member
    // counts as a user of the COMDATs it holds, which does not load it.)
    if !state.local_imports.is_empty()
        && let Some(owner) = keys.iter().find_map(|&key| {
            let Some(Resolved::Defined { rva, .. }) = state.resolve_key(key) else {
                return None;
            };
            let owner = state.owner_of(rva).filter(|&owner| member(owner))? as u32;
            let without = std::iter::once(owner).collect();
            (!now.contains(&key)
                && !self_only(key, owner)
                && unreferenced_without(state, key, (&patched, &gone), &without))
            .then_some(owner)
        })
    {
        return Err(format!(
            "{} may no longer be needed, and a reference to a local import (LNK4217) loads no member",
            state.objects[owner as usize].name
        ));
    }
    // Most names something else still refers to; only the rest need their
    // definer looked up.
    let mut owners: Vec<usize> = keys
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
    let gave_up: FxHashSet<usize> = (gave_up.iter().copied().filter(|&at| patched(at as u32)))
        .chain(left.into_iter().map(|owner| owner as usize))
        .filter(|&at| member(at) && !state.objects[at].is_removed())
        .collect();
    let loaded = loaded(&gave_up);
    owners.extend(gave_up.iter().copied().filter(|owner| !loaded.contains(owner)));
    // What still refers to such a member may be loaded by nothing but it, or by
    // others that only it leads to. Without section GC the patch compares the
    // selection.
    if let Some(table) = &state.collected {
        let users = |key: u128| {
            let undefined = undefined();
            let start = state.referenced.partition_point(|r| r.0 < key);
            let mut users: Vec<u32> = (state.referenced[start..].iter().take_while(|r| r.0 == key))
                .filter(|r| !patched(r.1) && !weak(r.1, key))
                .chain(undefined[undefined.partition_point(|r| r.0 < key)..].iter().take_while(|r| r.0 == key))
                .map(|r| r.1)
                .chain(table.users(key, patched, superseded))
                .collect();
            if let Ok(at) = state.names.search(key)
                && (state.used.get(at / 64)).is_none_or(|word| word >> (at % 64) & 1 == 1)
            {
                match state.referencers.binary_search_by_key(&(at as u32), |r| r.0) {
                    Ok(i) => {
                        let end = state.referencers.get(i + 1).map_or(state.referencer_objects.len(), |r| r.1 as usize);
                        let recorded = &state.referencer_objects[state.referencers[i].1 as usize..end];
                        users.extend(recorded.iter().filter(|&&object| !gone(object) && !weak(object, key)));
                    }
                    Err(_) if is_weakly_bound(state, key) && !strongly_used(state, key, &gone) => {}
                    Err(_) => return None,
                }
            }
            Some(users)
        };
        let members = std::cell::OnceCell::new();
        let is_member = |object: u32| {
            let members: &Vec<bool> =
                members.get_or_init(|| par.into_iter(0..state.objects.len()).map(member).collect());
            members.get(object as usize) == Some(&true)
        };
        let owner_of = |key: u128| match state.resolve_key(key) {
            Some(Resolved::Defined { rva, .. }) => state.owner_of(rva).map(|owner| owner as u32),
            _ => table.row(key).map(|row| row.owner),
        };
        // The names in use of each member, sorted.
        let defined = std::cell::OnceCell::new();
        let names = |object: u32| {
            let defined: &Vec<(u32, u128)> = defined.get_or_init(|| {
                is_member(0);
                let members = members.get().map_or(&[][..], Vec::as_slice);
                let kept = |owner: u32| members.get(owner as usize) == Some(&true) && !patched(owner);
                let of = |key: u128| owner_of(key).filter(|&owner| kept(owner)).map(|owner| (owner, key));
                let used = |at: &usize| (state.used.get(at / 64)).is_none_or(|word| word >> (at % 64) & 1 == 1);
                let mut defined: Vec<_> = par
                    .into_iter(0..state.names.len())
                    .filter(used)
                    .filter_map(|at| of(state.names.at(at).0))
                    .collect();
                defined.extend(state.referenced.iter().filter_map(|r| of(r.0)));
                defined.extend(undefined().iter().filter_map(|r| of(r.0)));
                defined.extend(table.owned(kept).into_iter().map(|(key, row)| (row.owner, key)));
                for (index, object) in objects {
                    let own = (object.symbols.iter())
                        .filter(|s| {
                            s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && s.section_number != 0
                        })
                        .map(|s| (*index as u32, name_key(object.symbol_name(&s))));
                    defined.extend(own);
                }
                par.sort_unstable(&mut defined);
                defined.dedup();
                defined
            });
            let start = defined.partition_point(|row| row.0 < object);
            defined[start..].iter().take_while(|row| row.0 == object).map(|row| row.1).collect()
        };
        let lost = |&(key, object): &(u128, u32)| undefined().binary_search(&(key, object)).is_err();
        // Most have a user that is no member, which needs no search.
        let open = |key: u128| users(key).is_some_and(|users| users.into_iter().all(is_member));
        let candidates: FxHashSet<u32> = (before.into_iter().filter(lost))
            .filter_map(|(key, _)| owner_of(key).filter(|&owner| is_member(owner) && open(key)))
            .chain(gave_up.into_iter().map(|owner| owner as u32))
            .filter(|&owner| !state.objects[owner as usize].is_removed() && !owners.contains(&(owner as usize)))
            .collect();
        owners.extend(unreached::unreached(candidates, is_member, names, users).into_iter().map(|at| at as usize));
    }
    let Some(&first) = owners.first() else {
        return Ok(retiring);
    };
    let effects = |index: usize| {
        let object = &state.objects[index];
        object.has_directives
            || object.ranges.iter().any(|r| r.0 & FIXED_RUN != 0)
            || object.detail.iter().flat_map(|d| &d.sections).any(|s| bald_pe_incr_model::keys::fixed_position(&s.key))
            || objects.iter().filter(|(at, _)| *at == index).any(|(_, object)| {
                bald_pe_incr_refs::policy::directs(object, false)
                    || (0..object.sections.len())
                        .any(|si| bald_pe_incr_refs::policy::fixed_position(object.section_name_at(si)))
            })
    };
    // The members a full link may then leave out: these, and what only they
    // pulled in, as far as the full link's few-referrer record and the
    // patches since say. A name with many users, or a root, stays.
    let closure = dropped_closure(state, owners, &asked, (&patched, &gone), &member);
    if let Some(members) = &closure
        && let Some(owner) = weakly_bound(state).find_map(|key| {
            let Some(Resolved::Defined { rva, .. }) = state.resolve_key(key) else {
                return None;
            };
            let owner = state.owner_of(rva)?;
            (members.contains(&(owner as u32)) && !kept(state, owner as u32, &now, (&patched, &gone), members))
                .then_some(owner)
        })
    {
        return Err(format!(
            "{} may no longer be needed, and a weak reference resolves to its definition",
            state.objects[owner].name
        ));
    }
    if let Some(members) = &closure
        && let Some(&(_, owner)) = stood_in.iter().find(|&&(_, owner)| members.contains(&(owner as u32)))
    {
        return common_returns(owner);
    }
    // Relinks repeat the full link's warnings, those about a member too.
    if let Some(members) = &closure
        && let Some(warnings) = cache.cache_path().and_then(bald_pe_relink_warnings::load)
        && let Some(name) = (members.iter().map(|&index| &state.objects[index as usize].name))
            .find(|name| warnings.iter().any(|warning| warning.mentions(name)))
    {
        return Err(format!("{name} may no longer be needed, and the full link printed a warning about it"));
    }
    let decline = closure.is_none_or(|members| members.into_iter().any(|index| effects(index as usize)));
    if decline {
        return Err(format!(
            "{} may no longer be needed, and a member's directives, initializers or TLS callbacks would go with it",
            state.objects[first].name
        ));
    }
    Ok(retiring)
}

/// The names weak references resolved to an archive member's definition of,
/// or to an import: a full link that loads neither gives those references
/// their default.
fn weakly_bound<'s>(state: &'s State<'_>) -> impl Iterator<Item = u128> + 's {
    state.kept_aliases.iter().map(|&(_, key)| key)
}

fn is_weakly_bound(state: &State, key: u128) -> bool {
    weakly_bound(state).any(|bound| bound == key)
}

/// Whether an object `skip` leaves in refers to `key` other than weakly.
/// Without a record of its users, no.
fn strongly_used(state: &State, key: u128, skip: &dyn Fn(u32) -> bool) -> bool {
    bald_pe_incr_live_users::users(state, key).is_some_and(|users| {
        (users.objects.into_iter())
            .any(|object| !skip(object) && state.kept_aliases.binary_search(&(object, key)).is_err())
    })
}

/// Whether something outside `dropped` still refers, not weakly, to a name
/// `owner` defines, which keeps it in a full link.
fn kept(
    state: &State,
    owner: u32,
    now: &FxHashSet<u128>,
    seen: (&dyn Fn(u32) -> bool, &dyn Fn(u32) -> bool),
    dropped: &FxHashSet<u32>,
) -> bool {
    (0..state.names.len()).any(|at| {
        let (key, resolved) = state.names.at(at);
        matches!(resolved, Resolved::Defined { rva, .. } if state.owner_of(rva) == Some(owner as usize))
            && (now.contains(&key) || !unreferenced_without(state, key, seen, dropped))
    })
}

/// Over-approximate the members a full link would no longer pull in once
/// `owners` go: each name one of them refers to that nothing else still
/// refers to brings its defining member with it. `None` past 64 members,
/// to bound the search.
fn dropped_closure(
    state: &State,
    owners: Vec<usize>,
    asked: &dyn Fn(u128, &FxHashSet<u32>) -> bool,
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
            if asked(key, &dropped) || !unreferenced_without(state, key, seen, &dropped) {
                continue;
            }
            let Some(Resolved::Defined { rva, .. }) = state.resolve_key(key) else {
                continue;
            };
            let Some(definer) = state.owner_of(rva) else {
                continue;
            };
            if member(definer) && dropped.insert(definer as u32) {
                if dropped.len() > 64 {
                    return None;
                }
                queue.push(definer as u32);
            }
        }
        let superseded = |object: u32| state.superseded(object);
        if let Some(table) = &state.collected {
            for key in table.referred(|of| of == object, superseded) {
                if asked(key, &dropped) || table.used(key, |of| (seen.0)(of) || dropped.contains(&of), superseded) {
                    continue;
                }
                let Some(definer) = table.row(key).map(|row| row.owner) else {
                    continue;
                };
                if member(definer as usize) && dropped.insert(definer) {
                    if dropped.len() > 64 {
                        return None;
                    }
                    queue.push(definer);
                }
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
    let unloads = |object: u32| dropped.contains(&object) || state.kept_aliases.binary_search(&(object, key)).is_ok();
    let start = state.referenced.partition_point(|r| r.0 < key);
    if (state.referenced[start..].iter()).take_while(|r| r.0 == key).any(|r| !patched(r.1) && !unloads(r.1)) {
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
                .all(|&object| gone(object) || unloads(object))
        }
        // Many users, or a root: still used, unless nothing uses it, or only
        // weakly.
        Err(_) => {
            (state.used.get(at / 64)).is_some_and(|word| word >> (at % 64) & 1 == 0)
                || is_weakly_bound(state, key)
                    && !strongly_used(state, key, &|object| gone(object) || dropped.contains(&object))
        }
    }
}

/// The first of `exporters` that a patched object referred to, or an earlier
/// patch recorded one did (`referred`), and nothing does now: its other users
/// are all `gone`, and none of its names is `used`.
fn left_out(
    exporters: &Exporters,
    (patched, gone): (impl Fn(u32) -> bool, impl Fn(u32) -> bool),
    referred: impl Fn(u128) -> bool,
    used: impl Fn(u128) -> bool,
) -> Option<u32> {
    // The names all of whose users are gone, and whether any of those was
    // patched: many members may share names of many users.
    let mut unused: FxHashMap<u128, bool> = FxHashMap::default();
    let left_out = exporters.members().find(|(object, names)| {
        for (key, users) in names.clone() {
            if users.len() > 16 && unused.contains_key(&key) {
                continue;
            }
            // Most members have another user, found at once.
            if users.iter().any(|user| user != object && !gone(*user)) {
                return false;
            }
            if users.len() > 16 && (gone(*object) || !users.contains(object)) {
                unused.insert(key, users.iter().any(|&user| patched(user)));
            }
        }
        let by_patched = |(key, users): (u128, &[u32])| {
            unused.get(&key) != Some(&false) && users.iter().any(|user| user != object && patched(*user))
        };
        (names.clone().any(by_patched) || names.clone().any(|(key, _)| referred(key)))
            && !names.clone().any(|(key, _)| used(key))
    });
    left_out.map(|(object, _)| object)
}

#[test]
fn exporters_are_left_out_as_when_each_listed_all_its_users() {
    let (mut state, mut found) = (7u64, 0);
    let mut below = move |limit: u64| {
        state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        (state >> 33) % limit
    };
    for _ in 0..4000 {
        // In half the cases enough users that a name's are remembered.
        let many = if below(2) == 0 { 6 } else { 40 };
        let mut some = |of: u32, one_in: u64| -> Vec<u32> { (0..of).filter(|_| below(one_in) == 0).collect() };
        let stays = some(many, if many == 6 { 3 } else { 40 });
        let patched: Vec<u32> = some(many, 3).into_iter().filter(|user| !stays.contains(user)).collect();
        let superseded: Vec<u32> = (0..many).filter(|user| !stays.contains(user) && !patched.contains(user)).collect();
        let (referred, used) = (some(5, 6), some(5, 6));
        let mut exporters = Exporters::default();
        for key in 0..5 {
            exporters.users.extend(some(many, if many == 6 { 3 } else { 2 }));
            exporters.names.push((key, exporters.users.len() as u32));
        }
        for object in 0..6 {
            exporters.defines.extend(some(5, 2).into_iter().map(|name| (object, name)));
        }
        let gone = |user: u32| patched.contains(&user) || superseded.contains(&user);
        let mut listed = exporters.members().map(|(object, names)| {
            let users: Vec<u32> =
                names.clone().flat_map(|(_, users)| users).copied().filter(|&u| u != object).collect();
            (object, names.map(|(key, _)| key as u32).collect::<Vec<_>>(), users)
        });
        let expected = listed.find(|(_, names, users)| {
            (users.iter().any(|user| patched.contains(user)) || names.iter().any(|name| referred.contains(name)))
                && users.iter().all(|&user| gone(user))
                && !names.iter().any(|name| used.contains(name))
        });
        let expected = expected.map(|(object, ..)| object);
        found += usize::from(expected.is_some());
        let has = |names: &[u32], key: u128| names.contains(&(key as u32));
        let left_out = left_out(
            &exporters,
            (|user| patched.contains(&user), gone),
            |key| has(&referred, key),
            |key| has(&used, key),
        );
        assert_eq!(left_out, expected);
    }
    assert!((200..3800).contains(&found), "{found}");
}
