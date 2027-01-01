//! A sufficient, order-independent proof that every retained member still loads.
//!
//! Run only after a demand disappears. Read symbol tables, not bodies or
//! relocations; ambiguous providers cannot certify an edge. Unlike reference
//! counts, traversal from loose inputs and command roots cannot root a cycle.
use bald_failure::Failure;
use bald_fast_relink_plan::ForeignChanges;
use bald_input_load::InputContext;
use bald_macho_incr_state::{GlobalState, StateView};
use bald_macho_patch_snapshot::Snapshot;
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::path::Path;

/// Who defines a name.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Provider {
    /// Exactly one retained member, by state object index.
    One(usize),
    Several,
    /// At least one unused member.
    Unselected,
}

pub type Inputs<'a, 'link> = (&'a InputContext<'link>, &'a Snapshot, &'a ForeignChanges, &'a [(String, String)]);

/// `gone` objects need not load; `changed` ones, by their current names,
/// those indexed past the state's objects among them, must.
pub fn retained(
    par: &bald_par::Par,
    state: &StateView<'_>,
    (context, snapshot, changes, renamed): Inputs<'_, '_>,
    required: &[&str],
    gone: &[usize],
    changed: &[crate::Unit<'_>],
) -> Result<(), Failure> {
    // Membership alone cannot certify the winning copy if extraction order
    // could change which of several weak definitions is first.
    if (0..state.global_count())
        .any(|index| state.global_at(index).flags & GlobalState::WEAK != 0 && state.weak_copy_counts(index).0 > 1)
    {
        return Err(Failure::Unproven);
    }
    // A gone object has no name, and holds nothing.
    let named = (0..state.object_count()).filter(|&index| !state.object_name(index).is_empty());
    let mut indices: FxHashMap<_, _> = named.clone().map(|index| (state.object_name(index), index)).collect();
    if indices.len() != named.count() {
        return Err(Failure::Unproven);
    }
    indices.extend(changed.iter().map(|object| (object.name, object.index)));
    let count = (changed.iter().map(|object| object.index + 1)).fold(state.object_count(), usize::max);
    let current: FxHashMap<_, _> = renamed.iter().map(|(old, new)| (old.as_str(), new.as_str())).collect();
    let previous: FxHashMap<_, _> = renamed.iter().map(|(old, new)| (new.as_str(), old.as_str())).collect();
    let mut graph = Graph {
        providers: FxHashMap::default(),
        refs: vec![Vec::new(); count],
        seen: vec![false; count],
        roots: Vec::new(),
    };
    // Codegen units that are gone are not read; new ones are roots.
    let gone_path = |path: &str| indices.get(path).is_some_and(|index| gone.contains(index));
    let files: Vec<(&str, bool)> = (snapshot.files.iter())
        .filter(|file| file.archive || !gone_path(&file.path))
        .map(|file| (file.path.as_str(), file.archive))
        .chain(changes.churn.iter().flat_map(|churn| &churn.added).map(|path| (path.as_str(), false)))
        .collect();
    let paths: Vec<&str> = files.iter().map(|&(path, _)| current.get(path).copied().unwrap_or(path)).collect();
    let changed = |path: &str| changes.files.iter().find(|file| file.path == path).map(|file| file.data);
    // Unnoted inputs map in parallel; others keep the loader's order.
    let early: Vec<_> = (par.iter(&paths))
        .map_par(|par, &path| {
            changed(path).map_or_else(|| bald_input_load::map_unnoted(par, context, Path::new(path)), |d| Some(Ok(d)))
        })
        .collect();
    let mut units = Vec::new();
    for ((&(original, archive), &path), early) in files.iter().zip(&paths).zip(early) {
        let data = match early {
            Some(data) => data.map_err(|_| Failure::Unproven)?,
            None => bald_input_load::mmap_input(par, context, Path::new(path)).map_err(|_| Failure::Io)?,
        };
        if archive {
            let name = context.storage().retain(path.to_owned());
            let thin = data.starts_with(bald_ar::THIN_MAGIC);
            let members = bald_input_archive::parse_archive_at_path(par, context, name, Path::new(path), data, thin)
                .map_err(|_| Failure::Unproven)?;
            for member in members {
                let old = previous.get(member.name).copied().unwrap_or(member.name);
                let index = indices.get(member.name).or_else(|| indices.get(old)).copied();
                units.push((member.name, member.data, index.filter(|index| !gone.contains(index)), false));
            }
        } else {
            units.push((
                path,
                data,
                Some(*indices.get(path).or_else(|| indices.get(original)).ok_or(Failure::Unproven)?),
                true,
            ));
        }
    }
    // Unusual layouts/autolink need a full replan, never a guessed edge.
    let symbols: Vec<_> = (par.iter(&units))
        .map(|&(name, data, ..)| bald_macho_archive_scan::scan_archive_symbols(name, data).ok().flatten())
        .collect();
    graph.providers.reserve(symbols.iter().flatten().map(|symbols| symbols.defined.len()).sum());
    for ((_, _, index, root), symbols) in units.into_iter().zip(symbols) {
        graph.add(symbols.ok_or(Failure::Unproven)?, index)?;
        graph.roots.extend(index.filter(|_| root));
    }
    // Nor can a definition a library or a tentative one may have stood in for.
    let supplied = (0..state.global_count()).map(|index| state.global_at(index));
    let supplied = supplied.filter(|global| global.flags & GlobalState::SUPPLIED != 0).map(|global| global.name);
    for name in supplied.chain(state.imports().map(|import| import.name)) {
        if let Some(provider @ Provider::One(_)) = graph.providers.get_mut(name.as_bytes()) {
            *provider = Provider::Several;
        }
    }
    // An ambiguous reference might select a previously unused member before
    // a retained member supplies the same name. Membership of old members
    // alone cannot certify the absence of that extra extraction (or error).
    // Each reference is looked up once, in parallel: the walk below then
    // follows indices (rust-analyzer's members make a million references).
    let edges: Vec<Vec<usize>> = (par.iter(&graph.refs))
        .map(|refs| {
            let mut edges = Vec::new();
            for name in refs {
                match graph.providers.get(name) {
                    Some(&Provider::One(provider)) => edges.push(provider),
                    Some(Provider::Unselected) => return None,
                    Some(Provider::Several) | None => {}
                }
            }
            Some(edges)
        })
        .collect::<Option<_>>()
        .ok_or(Failure::Unproven)?;
    for name in required {
        match graph.providers.get(name.as_bytes()) {
            Some(&Provider::One(index)) => graph.roots.push(index),
            Some(Provider::Unselected) => return Err(Failure::Unproven),
            Some(Provider::Several) | None => {}
        }
    }
    let mut reached = vec![false; count];
    while let Some(index) = graph.roots.pop() {
        if std::mem::replace(&mut reached[index], true) {
            continue;
        }
        graph.roots.extend_from_slice(&edges[index]);
    }
    // Unknown loading modes (force_load, ObjC) need no special assumptions:
    // this proof succeeds only if all old members load even as lazy members.
    (reached.into_iter().enumerate())
        .all(|(index, reached)| {
            reached || gone.contains(&index) || (index < state.object_count() && state.object_name(index).is_empty())
        })
        .then_some(())
        .ok_or(Failure::Unproven)
}

struct Graph<'a> {
    // Only `Provider::One` can certify a retained edge.
    providers: FxHashMap<&'a [u8], Provider>,
    refs: Vec<Vec<&'a [u8]>>,
    seen: Vec<bool>,
    roots: Vec<usize>,
}

impl<'a> Graph<'a> {
    fn add(
        &mut self,
        symbols: bald_macho_archive_scan::ArchiveSymbols<'a>,
        index: Option<usize>,
    ) -> Result<(), Failure> {
        for name in symbols.defined {
            self.providers
                .entry(name.bytes())
                .and_modify(|provider| {
                    *provider = match (*provider, index) {
                        (Provider::Unselected, _) | (_, None) => Provider::Unselected,
                        (Provider::One(_) | Provider::Several, Some(_)) => Provider::Several,
                    };
                })
                .or_insert(index.map_or(Provider::Unselected, Provider::One));
        }
        if let Some(index) = index {
            if std::mem::replace(&mut self.seen[index], true) {
                return Err(Failure::Unproven);
            }
            self.refs[index] = symbols.undefined.into_iter().map(|name| name.bytes()).collect();
        }
        Ok(())
    }
}
