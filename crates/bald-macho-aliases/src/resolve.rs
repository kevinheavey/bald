use anyhow::{Result, bail};
use bald_macho_core::Def;
use bald_macho_ids::DylibOrdinal;
use bald_macho_link_synthetics::common::Definition as CommonDefinition;
use bald_macho_names::{NameId, NameTable, diagnostic_symbol};
use rustc_hash::{FxHashMap, FxHashSet};

pub struct Resolved {
    pub warnings: Vec<String>,
    pub commons: FxHashMap<NameId, NameId>,
    pub imports: FxHashMap<NameId, NameId>,
}

pub fn resolve(
    aliases: &[(String, String)],
    commons: &FxHashMap<NameId, CommonDefinition>,
    globals: &mut bald_macho_names::map::NameMap<Def>,
    names: &mut NameTable,
    import_ordinal: &FxHashMap<NameId, DylibOrdinal>,
    demangle: bool,
    required: impl Fn(NameId) -> bool,
) -> Result<Resolved> {
    resolve_inner::<false>(aliases, commons, globals, names, import_ordinal, demangle, required)
}

pub fn resolve_with_warnings(
    aliases: &[(String, String)],
    commons: &FxHashMap<NameId, CommonDefinition>,
    globals: &mut bald_macho_names::map::NameMap<Def>,
    names: &mut NameTable,
    import_ordinal: &FxHashMap<NameId, DylibOrdinal>,
    demangle: bool,
    required: impl Fn(NameId) -> bool,
) -> Result<Resolved> {
    resolve_inner::<true>(aliases, commons, globals, names, import_ordinal, demangle, required)
}

fn resolve_inner<const WARN_MISSING: bool>(
    aliases: &[(String, String)],
    commons: &FxHashMap<NameId, CommonDefinition>,
    globals: &mut bald_macho_names::map::NameMap<Def>,
    names: &mut NameTable,
    import_ordinal: &FxHashMap<NameId, DylibOrdinal>,
    demangle: bool,
    required: impl Fn(NameId) -> bool,
) -> Result<Resolved> {
    let mut warnings = Vec::new();
    let mut import_targets = FxHashMap::default();
    let mut common_targets = FxHashMap::default();
    let mut alias_names = FxHashSet::default();
    for (_, alias) in aliases {
        let alias_id = names.intern_unchecked(alias.as_bytes());
        if !alias_names.insert(alias_id) || globals.contains_key(&alias_id) || commons.contains_key(&alias_id) {
            return Err(bald_error::resolution(format!(
                "duplicate symbol: {}",
                diagnostic_symbol(alias.as_bytes(), demangle)
            )));
        }
    }
    // A worklist: an alias waits on its base's name and resumes once that
    // resolves, as an alias chain can be tens of thousands long. Base names
    // are interned on first visit, in list order, as every alias is visited
    // once before any resumes.
    let mut queue: std::collections::VecDeque<(usize, NameId)> = aliases
        .iter()
        .enumerate()
        .filter_map(|(index, (_, alias))| {
            let id = names.intern_unchecked(alias.as_bytes());
            required(id).then_some((index, id))
        })
        .collect();
    let mut waiting: FxHashMap<NameId, Vec<(usize, NameId, NameId)>> = FxHashMap::default();
    let mut real_ids: Vec<Option<NameId>> = vec![None; aliases.len()];
    while let Some((index, alias_id)) = queue.pop_front() {
        let real_id = *real_ids[index].get_or_insert_with(|| names.intern_unchecked(aliases[index].0.as_bytes()));
        let common_target =
            common_targets.get(&real_id).copied().or_else(|| commons.contains_key(&real_id).then_some(real_id));
        if let Some(target) = common_target {
            globals.insert(alias_id, Def::Common { addr: 0 });
            common_targets.insert(alias_id, target);
        } else if let Some(&definition) = globals.get(&real_id) {
            globals.insert(alias_id, definition);
        } else if let Some(target) =
            import_targets.get(&real_id).copied().or_else(|| import_ordinal.contains_key(&real_id).then_some(real_id))
        {
            import_targets.insert(alias_id, target);
        } else {
            waiting.entry(real_id).or_default().push((index, real_id, alias_id));
            continue;
        }
        let resumed = waiting.remove(&alias_id).into_iter().flatten();
        queue.extend(resumed.map(|(index, _, alias_id)| (index, alias_id)));
    }
    let mut pending: Vec<_> = waiting.into_values().flatten().collect();
    pending.sort_unstable_by_key(|&(index, _, _)| index);
    if WARN_MISSING {
        for &(index, real_id, alias_id) in &pending {
            let (real, alias) = &aliases[index];
            warnings.push(format!(
                "undefined base symbol '{}' for alias '{}'",
                diagnostic_symbol(real.as_bytes(), demangle),
                diagnostic_symbol(alias.as_bytes(), demangle)
            ));
            // References to the alias are references to the undefined
            // base, which -U or -undefined dynamic_lookup may import:
            // no image defines the alias name itself.
            import_targets.insert(alias_id, real_id);
        }
    } else if let Some(&(index, _, _)) = pending.first() {
        let (real, alias) = &aliases[index];
        bail!(
            "-alias {} {}: no definition of {} in this link",
            diagnostic_symbol(real.as_bytes(), demangle),
            diagnostic_symbol(alias.as_bytes(), demangle),
            diagnostic_symbol(real.as_bytes(), demangle),
        );
    }
    Ok(Resolved { warnings, commons: common_targets, imports: import_targets })
}
