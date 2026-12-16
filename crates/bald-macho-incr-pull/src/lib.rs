use bald_input_load::InputContext;
use bald_macho_incr_changed::Changed;
use bald_macho_incr_state::StateView;

/// Recorded objects `indices`, as this link reads them: objects that did
/// not change but that the changed ones now need more of, such as
/// definitions dead stripping left out before. Each archive is mapped and
/// parsed once.
pub fn load_objects(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    state: &StateView<'_>,
    indices: &[usize],
    renamed: &[(String, String)],
) -> Result<Vec<Changed>, String> {
    let map = |path: &str| -> Result<&'static [u8], String> {
        let file = std::fs::File::open(context.resolve(std::path::Path::new(path)))
            .map_err(|_| format!("{path} cannot be read"))?;
        // SAFETY: a read-only view of an input, as every link takes.
        let map = unsafe { memmap2::Mmap::map(&file) }.map_err(|_| format!("{path} cannot be read"))?;
        Ok(&Box::leak(Box::new(map))[..])
    };
    let mut archives: rustc_hash::FxHashMap<String, rustc_hash::FxHashMap<String, &'static [u8]>> =
        rustc_hash::FxHashMap::default();
    let mut loaded = Vec::with_capacity(indices.len());
    for &index in indices {
        let recorded = state.object_name(index);
        let name =
            (renamed.iter()).find(|(old, _)| old == recorded).map_or(recorded, |(_, new)| new.as_str()).to_owned();
        let member = name.strip_suffix(')').and_then(|rest| rest.split_once('('));
        let Some((archive, _)) = member else {
            loaded.push(Changed { index, data: map(&name)?, name });
            continue;
        };
        if !archives.contains_key(archive) {
            let data = map(archive)?;
            let path: &'static str = Box::leak(archive.to_owned().into_boxed_str());
            let members = bald_input_archive::parse_archive::<false>(par, context, path, data)
                .map_err(|_| format!("{archive} does not parse"))?;
            // Each member's bytes, as a slice of the mapping, which lives on.
            let by_name = (members.iter())
                .filter_map(|member| {
                    let start = (member.data.as_ptr() as usize).checked_sub(data.as_ptr() as usize)?;
                    Some((member.name.to_owned(), data.get(start..start + member.data.len())?))
                })
                .collect();
            archives.insert(archive.to_owned(), by_name);
        }
        let data = *archives[archive].get(&name).ok_or_else(|| format!("{name} is no longer in its archive"))?;
        loaded.push(Changed { index, name, data });
    }
    Ok(loaded)
}

/// The recorded objects that define, in a part dead stripping dropped, a
/// name `changed` refers to; and those such objects refer to in turn. A
/// patch places them too, and knowing them up front spares placing the
/// changed objects twice to find them.
pub fn dropped_definers(
    par: &bald_par::Par,
    changed: &[Changed],
    parsed: &[bald_macho_input::MachoObject<'static>],
    state: &StateView<'_>,
    removed: &[usize],
) -> Vec<usize> {
    use rayon::prelude::*;
    // The changed objects, and those an archive lost: what a lost one
    // defined comes from the members that replaced it, or nowhere.
    let mut present: rustc_hash::FxHashSet<usize> =
        (changed.iter().map(|object| object.index)).chain(removed.iter().copied()).collect();
    let found: Vec<usize> = (par.iter(parsed))
        .flat_map_iter(|parsed| {
            let mut definers = Vec::new();
            {
                for symbol in &parsed.symbols {
                    if symbol.is_stab() || !symbol.is_ext() || symbol.is_defined_sect() {
                        continue;
                    }
                    if let Some(global) =
                        state.global_index_bytes(parsed.sym_name(symbol)).map(|index| state.global_at(index))
                        && global.addr == 0
                        && global.flags & bald_macho_incr_state::GlobalState::ABSOLUTE == 0
                        && let Some(definer) = global.definer
                    {
                        definers.push(definer.index());
                    }
                }
            }
            definers
        })
        .collect();
    dependency_closure(state, found, &mut present)
}

/// Include dropped providers recursively, with the caller's present objects excluded.
pub fn dependency_closure(
    state: &StateView<'_>,
    roots: Vec<usize>,
    present: &mut rustc_hash::FxHashSet<usize>,
) -> Vec<usize> {
    let mut queue: Vec<usize> = roots.into_iter().filter(|&index| present.insert(index)).collect();
    let mut pulled = Vec::new();
    while let Some(index) = queue.pop() {
        pulled.push(index);
        for global in state.refs(index) {
            let global = state.global_at(global);
            if global.addr == 0
                && global.flags & bald_macho_incr_state::GlobalState::ABSOLUTE == 0
                && let Some(definer) = global.definer.map(|definer| definer.index())
                && present.insert(definer)
            {
                queue.push(definer);
            }
        }
    }
    pulled.sort_unstable();
    pulled
}

/// The definers of what the changed objects dropped ([`dropped_definers`]),
/// loaded, and the bytes of the changed objects and them together: the
/// closure a patch would place, costed before the proofs that read every
/// input.
pub fn dropped_closure(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    state: &StateView<'_>,
    (changed, parsed): (&[Changed], &[bald_macho_input::MachoObject<'static>]),
    removed: &[usize],
    renamed: &[(String, String)],
) -> Result<(Vec<Changed>, u64), String> {
    let pulled = dropped_definers(par, changed, parsed, state, removed);
    let pulled = if pulled.is_empty() { Vec::new() } else { load_objects(par, context, state, &pulled, renamed)? };
    let bytes = changed.iter().chain(&pulled).map(|object| object.data.len() as u64).sum();
    Ok((pulled, bytes))
}

/// Declines a closure of `changed` bytes, of the image's `all`, that is
/// too large for a patch to beat a full link.
pub fn costed(changed: u64, all: u64) -> Result<(), bald_relink_reason::Decline> {
    if bald_performance_policy::macho::PRODUCTION.incremental_patch_pays(changed, all) {
        return Ok(());
    }
    Err(bald_relink_reason::Decline::new(
        bald_relink_reason::Kind::Performance,
        format!("the dependency closure changes {changed} of {all} object bytes, more than a patch pays for"),
    ))
}
