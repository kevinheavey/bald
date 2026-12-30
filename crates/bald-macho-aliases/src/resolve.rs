use crate::settle::{Meanings, Waiting, settle};
use anyhow::{Result, bail};
use bald_macho_core::Def;
use bald_macho_ids::DylibOrdinal;
use bald_macho_link_synthetics::common::Definition as CommonDefinition;
use bald_macho_name_map::NameMap;
use bald_macho_names::{NameId, NameTable, diagnostic_symbol};
use rustc_hash::FxHashSet;

pub struct Resolved {
    pub warnings: Vec<String>,
    pub commons: NameMap<NameId>,
    pub imports: NameMap<NameId>,
}

pub fn resolve(
    aliases: &[(String, String)],
    commons: &NameMap<CommonDefinition>,
    globals: &mut NameMap<Def>,
    names: &mut NameTable,
    import_ordinal: &NameMap<DylibOrdinal>,
    demangle: bool,
    required: impl Fn(NameId) -> bool,
) -> Result<Resolved> {
    resolve_inner::<false>(aliases, commons, globals, names, import_ordinal, demangle, required)
}

pub fn resolve_with_warnings(
    aliases: &[(String, String)],
    commons: &NameMap<CommonDefinition>,
    globals: &mut NameMap<Def>,
    names: &mut NameTable,
    import_ordinal: &NameMap<DylibOrdinal>,
    demangle: bool,
    required: impl Fn(NameId) -> bool,
) -> Result<Resolved> {
    resolve_inner::<true>(aliases, commons, globals, names, import_ordinal, demangle, required)
}

/// Where names have their meanings: tentative storage first, then
/// definitions, then libraries.
struct Found<'a> {
    commons: &'a NameMap<CommonDefinition>,
    globals: &'a mut NameMap<Def>,
    import_ordinal: &'a NameMap<DylibOrdinal>,
    /// The storage and the import that each alias of one stands for.
    common_targets: NameMap<NameId>,
    import_targets: NameMap<NameId>,
}

impl Meanings<NameId> for Found<'_> {
    fn follow(&mut self, alias: NameId, real: NameId) -> bool {
        let known = |targets: &NameMap<NameId>, own: bool| targets.get(&real).copied().or_else(|| own.then_some(real));
        if let Some(target) = known(&self.common_targets, self.commons.contains_key(&real)) {
            self.globals.insert(alias, Def::Common { addr: 0 });
            self.common_targets.insert(alias, target);
        } else if let Some(&definition) = self.globals.get(&real) {
            self.globals.insert(alias, definition);
        } else if let Some(target) = known(&self.import_targets, self.import_ordinal.contains_key(&real)) {
            self.import_targets.insert(alias, target);
        } else {
            return false;
        }
        true
    }
}

#[derive(Default)]
struct Parked(NameMap<Vec<usize>>);

impl Waiting<NameId> for Parked {
    fn wait(&mut self, real: NameId, alias: usize) {
        self.0.entry(real).or_default().push(alias);
    }
    fn resume(&mut self, name: NameId, queue: &mut Vec<usize>) {
        if let Some(aliases) = self.0.remove(&name) {
            queue.extend(aliases);
        }
    }
}

fn resolve_inner<const WARN_MISSING: bool>(
    aliases: &[(String, String)],
    commons: &NameMap<CommonDefinition>,
    globals: &mut NameMap<Def>,
    names: &mut NameTable,
    import_ordinal: &NameMap<DylibOrdinal>,
    demangle: bool,
    required: impl Fn(NameId) -> bool,
) -> Result<Resolved> {
    let mut warnings = Vec::new();
    let (import_targets, common_targets) = Default::default();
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
    // Base names are interned in list order.
    let listed: Vec<(usize, (NameId, NameId))> = (aliases.iter().enumerate())
        .filter_map(|(index, (real, alias))| {
            let alias = names.intern_unchecked(alias.as_bytes());
            required(alias).then(|| (index, (names.intern_unchecked(real.as_bytes()), alias)))
        })
        .collect();
    let pairs: Vec<_> = listed.iter().map(|&(_, pair)| pair).collect();
    let mut waiting = Parked::default();
    let mut found = Found { commons, globals, import_ordinal, common_targets, import_targets };
    settle(&pairs, (0..pairs.len()).collect(), &mut found, &mut waiting);
    let Found { common_targets, mut import_targets, .. } = found;
    let mut pending: Vec<_> = waiting.0.into_values().flatten().collect();
    pending.sort_unstable();
    let pending: Vec<_> = pending.into_iter().map(|at| listed[at]).collect();
    if WARN_MISSING {
        for &(index, (real_id, alias_id)) in &pending {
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
    } else if let Some(&(index, _)) = pending.first() {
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
