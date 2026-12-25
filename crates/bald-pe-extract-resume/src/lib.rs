//! Continue a finished GNU archive walk with auto-import's alias object,
//! rather than walk every input again, where that gives the restart's result.
//!
//! The alias object is the last input and defines nothing; it references
//! `__imp_` names (and the pseudo-relocation runtime) at the command line's
//! start. A restart's walk then repeats the last one, plus, at their places
//! in walk order, the members those references pull. When each pulls a short
//! import member whose names nothing defined, and every other reference
//! schedules the member it pulled before, that is the last walk with the
//! imports added. Anything else restarts.
use anyhow::{Context, Result};
use bald_archive_extract::{Frontier, IdState};
use bald_coff_archive as coff_archive;
use bald_pe_extract_scan::providers::{Providers, State};
use bald_pe_extract_types::{ArchiveSymbols, ExtractionCache, ParsedCoff, cached_archive_symbols};
use bald_pe_extract_types::{MemberKey, direct_object_key};
use rustc_hash::{FxHashMap, FxHashSet};
use std::{path::PathBuf, sync::Arc};

type Member = (usize, u64);
/// A load's place in walk order: event, pass, archive, member offset, name.
pub type Key = (u64, usize, usize, u64, usize);

#[derive(Default)]
enum LoadOrder {
    #[default]
    Empty,
    Ordered(Key),
    Unordered,
}

impl LoadOrder {
    fn record(&mut self, key: Key) {
        *self = match self {
            Self::Unordered => return,
            Self::Ordered(last) if key < *last => Self::Unordered,
            Self::Empty | Self::Ordered(_) => Self::Ordered(key),
        };
    }
}

/// A walk's member loads, recorded as it makes them.
#[derive(Default)]
pub struct Loads {
    /// Each member's load.
    first: FxHashMap<Member, Key>,
    /// Each loaded short import's, in the order the walk added them.
    imports: Vec<Key>,
    /// The other members, in the order the walk loaded them.
    objects: Vec<MemberKey>,
    order: LoadOrder,
}
impl Loads {
    pub fn load(&mut self, checked: MemberKey, name: usize, frontier: &Frontier<'_>, import: bool) {
        let member = checked.location();
        let key = (frontier.event(), frontier.pass(), member.0, member.1, name);
        self.order.record(key);
        self.first.entry(member).or_insert(key);
        if import {
            self.imports.push(key);
        } else {
            self.objects.push(checked);
        }
    }
}

/// A finished GNU walk, kept until the driver knows whether it appends the
/// auto-import object.
pub struct Snapshot<'a> {
    inputs: usize,
    entry: String,
    eager: usize,
    state: IdState,
    providers: Option<State>,
    /// The walk's objects in input order, then load order, with summaries.
    objects: Vec<ParsedCoff<'a>>,
    summaries: Vec<Arc<ArchiveSymbols>>,
    loads: Loads,
    missing: FxHashSet<usize>,
    import_names: usize,
    archives: usize,
    result: Option<(Vec<ParsedCoff<'a>>, Vec<coff_archive::ShortImport>)>,
}

/// A walk's end state, for `Snapshot::new`.
pub struct Walk<'c> {
    pub inputs: usize,
    pub entry: &'c str,
    pub eager: usize,
    pub state: IdState,
    pub providers: Providers,
    pub loads: Loads,
}

impl<'a> Snapshot<'a> {
    /// `None` where loads were not made in walk order (a continued walk).
    /// The walk's `objects` in input then load order, and their `summaries`.
    pub fn new(
        walk: Walk<'_>,
        (objects, summaries): (Vec<ParsedCoff<'a>>, &[Arc<ArchiveSymbols>]),
        (missing, import_names, archives): (&FxHashSet<usize>, usize, usize),
    ) -> Option<Self> {
        let Walk { inputs, entry, eager, state, providers, loads } = walk;
        (!matches!(loads.order, LoadOrder::Unordered)).then(|| Self {
            inputs,
            entry: entry.to_owned(),
            eager,
            state,
            providers: Some(providers.into_state()),
            objects,
            summaries: summaries.to_vec(),
            loads,
            missing: missing.clone(),
            import_names,
            archives,
            result: None,
        })
    }
    /// The walk's result, which a restart would drop, for `resume`.
    pub fn hand_back(&mut self, objects: Vec<ParsedCoff<'a>>, imports: Vec<coff_archive::ShortImport>) {
        self.result = Some((objects, imports));
    }
}

pub enum Resumed<'a> {
    Done(Vec<ParsedCoff<'a>>, Vec<coff_archive::ShortImport>, Box<Snapshot<'a>>),
    /// Walk again, from these eager objects.
    Restart(Vec<ParsedCoff<'a>>),
}

/// Continue `snapshot`'s walk with the auto-import object `prepare` added
/// as the last of `eager`, or hand `eager` back for a full walk.
pub fn resume<'a>(
    par: &bald_par::Par,
    mut snapshot: Box<Snapshot<'a>>,
    (paths, entry): (&[PathBuf], &str),
    mut eager: Vec<ParsedCoff<'a>>,
    cache: &mut ExtractionCache<'a>,
) -> Result<Resumed<'a>> {
    let slot = snapshot.inputs;
    let same_inputs = paths.len() == slot + 1
        && paths[slot].as_os_str() == bald_coff_types::SyntheticObject::AutoImport.name()
        && entry == snapshot.entry
        && cache.object_slots.last() == Some(&slot)
        && eager.len() == snapshot.eager + 1
        && (eager.iter().zip(&snapshot.objects[..snapshot.eager])).all(|(a, b)| Arc::ptr_eq(a, b))
        && cache.archives.len() == snapshot.archives
        && cache.names.import_names().len() == snapshot.import_names
        && !cache.scan_groups.contains_key(&slot)
        && cache.retained_native_members.is_empty()
        && cache.optional_roots.is_empty()
        && cache.rewrite_member.is_none()
        && snapshot.objects.len() == snapshot.eager + snapshot.loads.objects.len()
        && cache.gnu_member_events.len() >= snapshot.loads.objects.len();
    let Some((objects, mut imports)) = snapshot.result.take().filter(|_| same_inputs) else {
        return Ok(Resumed::Restart(eager));
    };
    let object = eager.pop().expect("the auto-import object");
    let symbols = cached_archive_symbols(&object, direct_object_key(slot), &mut cache.names, &mut cache.symbols, true);
    let Some(mut providers) = snapshot.providers.take().map(Providers::from_state) else {
        eager.push(object);
        return Ok(Resumed::Restart(eager));
    };
    if !symbols.defined.is_empty() || symbols.alternate_names || !providers.add_input(slot) {
        eager.push(object);
        return Ok(Resumed::Restart(eager));
    }
    let Some(plan) = plan(&snapshot, &mut providers, &symbols, (cache, paths)) else {
        eager.push(object);
        return Ok(Resumed::Restart(eager));
    };
    // Apply: nothing above changed the extraction cache.
    let state = &mut snapshot.state;
    for &id in &symbols.undefined {
        state.reference(id)?;
    }
    let eager_imports = imports.len() - snapshot.loads.imports.len();
    for (key, member, import, defined) in plan.loads {
        let at = snapshot.loads.imports.partition_point(|&loaded| loaded < key);
        snapshot.loads.imports.insert(at, key);
        snapshot.loads.first.insert(member, key);
        imports.insert(eager_imports + at, import);
        state.add_definitions(defined)?;
    }
    for name in plan.claims {
        if !state.is_defined(name) {
            state.claim(name);
        }
    }
    cache.missing_definers = std::mem::take(&mut snapshot.missing);
    cache.missing_definers.extend(plan.missing);
    cache.active_alias_targets.clear();
    // The restart loads the walk's members again, numbering their loads
    // after this walk's: renumber them, as its loads would.
    let walked: FxHashMap<usize, usize> =
        snapshot.objects.iter().enumerate().map(|(at, object)| (Arc::as_ptr(object) as usize, at)).collect();
    let order: Vec<usize> = objects.iter().map(|object| walked[&(Arc::as_ptr(object) as usize)]).collect();
    drop(objects);
    let loaded = snapshot.loads.objects.len();
    let first = cache.gnu_member_events.len() - loaded;
    cache.gnu_member_events.extend_from_within(first..);
    let walk = std::mem::take(&mut snapshot.objects);
    for (at, object) in walk.into_iter().enumerate() {
        let Some(&member) = at.checked_sub(snapshot.eager).and_then(|load| snapshot.loads.objects.get(load)) else {
            snapshot.objects.push(object);
            continue;
        };
        drop(object);
        let cached = cache.objects.get_mut(&member.object_key()).context("a loaded member is cached")?;
        let order = first + loaded + at - snapshot.eager + 1;
        Arc::make_mut(cached).origin =
            cached.origin.try_with_load_order(order, true).context("PE load order exceeds 31 bits")?;
        snapshot.objects.push(cached.clone());
    }
    let mut objects: Vec<_> = order.into_iter().map(|at| snapshot.objects[at].clone()).collect();
    // The restart's order: GNU sorts its objects by arrival.
    providers.restore_events(&mut cache.gnu_member_events);
    let at = providers.loads().insertion(&objects, &object);
    providers.restore_events(&mut cache.gnu_member_events);
    let at = at.context("missing PE load event")?;
    objects.insert(at, object.clone());
    snapshot.objects.insert(snapshot.eager, object);
    snapshot.summaries.insert(snapshot.eager, symbols);
    cache.aliases.sync(par, &snapshot.objects, &snapshot.summaries);
    cache.aliases.scan_alternates(par, &snapshot.objects, &snapshot.summaries)?;
    anyhow::ensure!(cache.aliases.alternates().is_empty(), "the auto-import object has no alternate names");
    snapshot.inputs += 1;
    snapshot.eager += 1;
    snapshot.providers = Some(providers.into_state());
    snapshot.import_names = cache.names.import_names().len();
    Ok(Resumed::Done(objects, imports, snapshot))
}

struct Plan {
    loads: Vec<(Key, Member, coff_archive::ShortImport, [usize; 3])>,
    claims: Vec<usize>,
    missing: Vec<usize>,
}

/// What the restart would add, or `None` where it would differ otherwise.
fn plan(
    snapshot: &Snapshot<'_>,
    providers: &mut Providers,
    symbols: &ArchiveSymbols,
    (cache, paths): (&ExtractionCache<'_>, &[PathBuf]),
) -> Option<Plan> {
    let (state, names) = (&snapshot.state, &cache.names);
    let mut fresh: Vec<(Key, Member)> = Vec::new();
    let mut missing = Vec::new();
    for &id in &symbols.undefined {
        let before = providers.referenced(id);
        // The object is read with the command line, before any member.
        providers.reference_at(id, 0);
        let Some(member) = providers.resolve(id, &cache.definers) else {
            missing.push(id);
            continue;
        };
        let key = (providers.arrival(id, member.0), 0, member.0, member.1, id);
        if before.is_some() || state.is_defined(id) {
            // The walk loaded this member at the same place: for this name or
            // another (`id` is then defined, so a claim adds nothing).
            let place = |key: &Key| (key.0, key.1, key.2, key.3);
            if snapshot.loads.first.get(&member).is_some_and(|first| place(first) == place(&key))
                && state.is_defined(id)
            {
                continue;
            }
            return None;
        }
        if providers.direct_after_import(id, member, &cache.definers).is_some()
            || providers.import_satisfied(id, member, &cache.definers, |id| state.is_defined(id))
        {
            return None;
        }
        fresh.push((key, member));
    }
    // As the walk takes them: in key order, skipping a name an earlier load
    // defined and claiming one whose member is already loaded.
    fresh.sort_unstable();
    let mut loads: Vec<(Key, Member, coff_archive::ShortImport, [usize; 3])> = Vec::new();
    let mut claims = Vec::new();
    let mut defined: FxHashSet<usize> = FxHashSet::default();
    for (key, member) in fresh {
        if defined.contains(&key.4) {
            continue;
        }
        if loads.iter().any(|load| load.1 == member) {
            claims.push(key.4);
            continue;
        }
        if snapshot.loads.first.contains_key(&member) {
            return None;
        }
        let Some(coff_archive::Member::Import(bytes)) = cache.archives.get(&member.0)?.member(member.1) else {
            return None;
        };
        let mut import = coff_archive::parse_short_import(bytes).ok()?;
        import.library = bald_input_file_name::of_path(paths.get(member.0)?).into_owned();
        import.member = member;
        let indirect = names.lookup(&[b"__imp_".as_slice(), import.name.as_slice()].concat())?;
        let public = if import.import_type == coff_archive::IMPORT_TYPE_DATA {
            if key.4 != indirect {
                return None;
            }
            indirect
        } else {
            names.lookup(import.name.as_slice())?
        };
        // A name the walk defined would have changed it.
        if state.is_defined(public) || state.is_defined(indirect) {
            return None;
        }
        defined.extend([key.4, public, indirect]);
        loads.push((key, member, import, [key.4, public, indirect]));
    }
    Some(Plan { loads, claims, missing })
}

#[test]
fn a_load_inversion_cannot_be_hidden_by_later_ordered_members() {
    let mut order = LoadOrder::default();
    let second = (1, 0, 2, 0, 0);
    order.record(second);
    order.record(second);
    assert!(matches!(order, LoadOrder::Ordered(_)));
    order.record((1, 0, 1, 0, 0));
    order.record(second);
    assert!(matches!(order, LoadOrder::Unordered));
}
