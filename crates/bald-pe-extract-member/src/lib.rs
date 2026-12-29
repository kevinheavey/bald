//! Load one archive member as a selection walk takes it.
//!
//! A function, not a closure over the walk's locals: what it may change is
//! its arguments. The walk's own state is the [`WalkMut`] it is given, which
//! a resumed walk saves and restores whole; everything else it changes is in
//! [`Caches`], state kept across rounds that only grows, so a resumed walk
//! may find it ahead of the round it resumes. State a load changes must be
//! one or the other.
use anyhow::{Context, Result};
use bald_archive_extract::Frontier;
use bald_coff as coff;
use bald_coff_archive as coff_archive;
use bald_pe_archive_names::ArchiveNames;
use bald_pe_driver_lto::lto::Lto;
use bald_pe_extract_fresh::Fresh;
use bald_pe_extract_queue::Loaded;
use bald_pe_extract_steps::Parsed;
use bald_pe_extract_types::{
    ArchiveSymbols, CachedArchive, MemberKey, MemberRewrite, ObjectKey, ParsedCoff, PlannedSymbols, SymbolCache,
    cached_archive_symbols,
};
use bald_pe_extract_walk::WalkMut;
use bald_pe_selection_facts::replay;
use bald_pe_thin_ahead::ThinMember;
use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;
use std::io::Write as _;
use std::path::PathBuf;
use std::sync::Arc;

pub mod ahead;
pub mod behind;
pub mod loader;

type Member = (usize, u64);

/// What a load reads and does not change.
pub struct Inputs<'c, 'a> {
    pub archives: &'c FxHashMap<usize, CachedArchive<'a>>,
    pub paths: &'c [PathBuf],
    pub datas: &'c [&'a [u8]],
    pub context: &'c bald_input_load::InputContext<'a>,
    /// Whether thin members are read ahead too (not while `--verbose`
    /// reports opens as they happen).
    pub thin_ahead: bool,
    pub rewrite: Option<&'a MemberRewrite<'a>>,
    /// Recorded selection facts to replay members from, if any.
    pub recorded: Option<&'c dyn bald_pe_symbol_plan::RecordedMembers<'a>>,
    /// Each name's archive definer, for reading ahead.
    pub definers: &'c [Option<Member>],
    /// GNU's providers, in a GNU walk.
    pub gnu: Option<&'c bald_pe_extract_scan::providers::Providers>,
    pub gnu_mode: bool,
    /// An ARM64EC link, whose imports define their ARM64EC names too.
    pub arm64ec: bool,
    /// Where to offer each member's types, if they are wanted.
    pub types_ahead: Option<&'c bald_pdb_type_facts::ahead::Queue<'a>>,
}

/// What a load changes besides its walk: kept across rounds, and only added
/// to, so a resumed walk can find it ahead of the round it resumes.
pub struct Caches<'c, 'l, 'a> {
    pub objects: &'c mut FxHashMap<ObjectKey, ParsedCoff<'a>>,
    pub symbols: &'c mut SymbolCache<'a>,
    pub names: &'c mut ArchiveNames<'a>,
    pub lto: &'c mut Lto<'l, 'a>,
    /// Members considered for reading ahead.
    pub speculated: &'c mut FxHashSet<Member>,
    /// A GNU walk's loads, as its continuation records them.
    pub loads: Option<&'c mut bald_pe_extract_resume::Loads>,
    /// What the lld-link walk these are for read ahead.
    pub ahead: ahead::Ahead<'a>,
}

/// What a load gave its walk.
pub enum Load<'a> {
    /// Only a claim on the name: a member loaded already, or a short import.
    Claim(Arc<ArchiveSymbols>),
    /// An object, which the walk now holds last, with its symbols.
    Object(ParsedCoff<'a>, Arc<ArchiveSymbols>),
}

impl Load<'_> {
    pub fn symbols(&self) -> &Arc<ArchiveSymbols> {
        match self {
            Load::Claim(symbols) | Load::Object(_, symbols) => symbols,
        }
    }
}

/// Load `loc` for the name `reason` into `walk`.
pub fn load<'a>(
    par: &bald_par::Par,
    walk: &mut WalkMut<'_, 'a>,
    (inputs, caches): (&Inputs<'_, 'a>, &mut Caches<'_, '_, 'a>),
    loc: Member,
    reason: usize,
    frontier: &Frontier<'_>,
) -> Result<Load<'a>> {
    let Inputs {
        archives,
        paths,
        datas,
        context,
        thin_ahead,
        rewrite,
        recorded,
        definers,
        gnu,
        gnu_mode,
        arm64ec,
        types_ahead,
    } = *inputs;
    if gnu.is_some_and(|g| g.import_satisfied(reason, loc, definers, |id| frontier.is_defined(id))) {
        return Ok(Load::Claim(Arc::default()));
    }
    walk.claims.insert(reason);
    if !walk.members.insert(loc) {
        let defined = if gnu.is_some_and(|g| g.direct_after_import(reason, loc, definers).is_some()) {
            Vec::new()
        } else {
            vec![reason]
        };
        return Ok(Load::Claim(Arc::new(ArchiveSymbols { defined, ..Default::default() })));
    }
    if context.verbose() && !gnu_mode && caches.lto.first_report(loc) {
        report_load(&archives[&loc.0], &paths[loc.0], loc.1, caches.names.name(reason).unwrap_or_default());
    }
    // The member's header, read once: each read walks it again.
    let key = MemberKey::new(loc).with_context(|| {
        format!("{}: archive index names missing member at {:#x}", bald_input_file_name::of_path(&paths[loc.0]), loc.1)
    })?;
    let member = archives[&loc.0].member(loc.1);
    if rayon::current_num_threads() > 1
        && !caches.objects.contains_key(&key.object_key())
        && member.is_some_and(|member| {
            matches!(member, coff_archive::Member::Coff(_))
                || thin_ahead && matches!(member, coff_archive::Member::Thin(_))
        })
        && caches.speculated.insert(loc)
    {
        // `loc` is in `speculated`, so of the names it defines none adds it again.
        let wanted = frontier.pending().filter_map(|id| definers.get(id).copied().flatten());
        let seeds: Vec<_> = std::iter::once(loc).chain(wanted.filter(|&key| caches.speculated.insert(key))).collect();
        // Parse in parallel what selection can reach from here: members the
        // pending names pull, then members their references pull, skipping
        // names already defined. Each parsed member spawns the members it
        // reaches first, rather than the reach advancing a level at a time:
        // waiting out each level's slowest member held O3DE's selection at
        // five busy CPUs for 200 ms. What is reached is the same either way,
        // and it is cached in member order. Selection, symbol interning and
        // directive order remain serial. Errors in speculative members are
        // ignored here; a selected malformed member is parsed normally below
        // and reports the diagnostic.
        let known = &*caches.names;
        let loaded = &*walk.members;
        let cached = &*caches.objects;
        let parse = |par: &bald_par::Par, checked: MemberKey| {
            let key = checked.location();
            let member = speculative_member(par, archives, paths, key, thin_ahead, context, rewrite)?;
            let (name, bytes, thin) = match member {
                SpeculativeMember::Embedded { name, bytes } => (name, bytes, None),
                SpeculativeMember::Thin { name, parse_bytes, input } => (name, parse_bytes, Some(input)),
            };
            let archive = &archives[&key.0];
            let length = if archive.lazy_object { 0 } else { bald_input_file_name::of_path(&paths[key.0]).len() };
            let length = u32::try_from(length).ok()?;
            // A recorded member replays its facts instead.
            let replayable = recorded.filter(|_| thin.is_none() && !archives[&key.0].lazy_object);
            let (object, planned) =
                match replay::prepare(replayable, (archives, paths), key, name.clone(), bytes).ok()? {
                    Some(replay::Prepared { object, plan, ids, weak }) => {
                        (object, PlannedSymbols::from_plan(plan, weak, ids, known, 0))
                    }
                    None => {
                        let mut object = coff::CoffObject::parse(name, bytes).ok()?;
                        if gnu_mode {
                            object.retain_gnu_directives();
                        }
                        if let (Some(ahead), Ok(types)) = (types_ahead, object.codeview_types()) {
                            ahead.offer(types);
                        }
                        let planned = PlannedSymbols::new(&object, known, gnu_mode);
                        (object, planned)
                    }
                };
            let mut next: Vec<_> = planned
                .known_references()
                .filter(|&id| !frontier.is_defined(id))
                .filter_map(|id| definers.get(id).copied().flatten())
                .filter(|member| !loaded.contains(member))
                .collect();
            next.sort_unstable();
            next.dedup();
            let planned = Some(planned);
            Some((ahead::Member { key: checked, object: Arc::new(object), planned, thin, length }, next))
        };
        let speculated = bald_par::Mutex::new(std::mem::take(caches.speculated));
        let parsed = bald_par::Mutex::new(Vec::new());
        let reach = Reach { parse: &parse, cached, speculated: &speculated, parsed: &parsed };
        par.scope(|_, scope| {
            seeds.into_iter().for_each(|key| scope.spawn(move |par, scope| reach.visit(par, scope, key)));
        });
        *caches.speculated = speculated.into_inner();
        let mut parsed = parsed.into_inner();
        par.sort_unstable_by_key(&mut parsed, |member: &ahead::Member<'a>| member.key);
        caches.lto.thin.expect(parsed.len());
        let ready = !gnu_mode && !context.verbose() && recorded.is_none() && parsed.len() >= ahead::MIN_MEMBERS;
        // `loc` is loaded here, and the others too if they are few.
        for member in parsed.iter_mut().filter(|member| !ready || member.key.location() == loc) {
            let key = member.key;
            if let Some(thin) = member.thin.take() {
                caches.lto.thin.adopt(key.location(), thin);
            }
            caches.objects.insert(key.object_key(), member.object.clone());
            caches.symbols.planned.extend(member.planned.take().map(|planned| (key.object_key(), planned)));
        }
        if ready {
            caches.ahead.parsed = parsed;
        }
    }
    let (bytes, thin) = match member {
        Some(coff_archive::Member::Coff(bytes) | coff_archive::Member::Import(bytes)) => (bytes, false),
        // Each default-library round selects the same members again: a
        // parsed one read before needs neither its path nor bytes.
        Some(coff_archive::Member::Thin(_))
            if caches.objects.contains_key(&key.object_key()) && caches.lto.thin.selected_before(loc) =>
        {
            (&[][..], false)
        }
        Some(coff_archive::Member::Thin(_)) => {
            let bytes = match caches.lto.thin.take(loc, &context.dependency_ledger()) {
                Some(bytes) => bytes,
                None => {
                    let (path, _) = archives[&loc.0].thin_member(&paths[loc.0], loc.1).context("thin member")?;
                    caches.lto.load_thin(par, &path).with_context(|| {
                        format!("cannot read thin archive member {} from {}", path.display(), paths[loc.0].display())
                    })?
                }
            };
            (rewrite.and_then(|rewrite| rewrite(bytes)).unwrap_or(bytes), true)
        }
        Some(coff_archive::Member::Meta) | None => anyhow::bail!(
            "{}: archive index names missing member at {:#x}",
            bald_input_file_name::of_path(&paths[loc.0]),
            loc.1
        ),
    };
    // A thin archive's member file may itself be a short import object,
    // which loads as the same member stored inline would.
    let import =
        matches!(member, Some(coff_archive::Member::Import(_))) || thin && coff_archive::is_short_import(bytes);
    if let Some(loads) = caches.loads.as_deref_mut() {
        loads.load(key, reason, frontier, import);
    }
    if import {
        // Import libraries take part in the same lazy, ordered archive
        // resolution as object members, so the first archive's index
        // picks the DLL when two import libraries export the same name.
        let import = short_import(paths, loc, bytes)?;
        let [public, indirect] = import_names(&import).map(|name| caches.names.intern(&name));
        let (public, defined) = if gnu_mode && import.import_type == coff_archive::IMPORT_TYPE_DATA {
            // A GNU data import supplies the IAT spelling. A bare data
            // reference is bound by the later auto-import pass if still
            // unresolved after reading ordinary definitions.
            (indirect, vec![indirect])
        } else {
            imported_ids(&import, reason, [public, indirect])
        };
        let mut symbols = ArchiveSymbols { defined, ..Default::default() };
        if arm64ec {
            // lld-link's ARM64EC names of the import, and a function
            // import's call helper, which the link then needs.
            let ec_names = bald_pe_arm64ec_imports::defined_names(&import.name, import.import_type);
            symbols.defined.extend(ec_names.into_iter().map(|name| caches.names.intern_owned(name)));
            if import.import_type == coff_archive::IMPORT_TYPE_CODE {
                symbols.undefined.push(caches.names.intern(bald_pe_arm64ec_imports::ICALL_HELPER));
            }
        }
        walk.imports.push(import);
        walk.import_ids.push((public, indirect));
        return Ok(Load::Claim(Arc::new(symbols)));
    }
    let length = if archives[&loc.0].lazy_object {
        0
    } else {
        u32::try_from(bald_input_file_name::of_path(&paths[loc.0]).len())?
    };
    let rank = u32::try_from(loc.0)?;
    let arrival = gnu.map(|gnu| gnu.loaded(frontier.event())).transpose()?;
    let object = if let Some(object) = caches.objects.get_mut(&key.object_key()) {
        set_origin(object, length, rank, arrival)?;
        object.clone()
    } else {
        let name = if thin {
            archives[&loc.0].thin_member(&paths[loc.0], loc.1).context("thin member")?.1
        } else {
            archives[&loc.0].object_name(&paths[loc.0], loc.1)
        };
        let archive = &archives[&loc.0];
        let recorded = recorded.filter(|_| !thin && !archive.lazy_object);
        let names = &mut *caches.names;
        let mut object =
            match replay::member(recorded, (archives, paths), (key, name.clone()), bytes, names, caches.symbols)? {
                Some(object) => Arc::new(object),
                None if archive.lazy_object => caches.lto.parse(par, name, bytes)?,
                None => caches.lto.parse_archive(par, name, bytes, &paths[loc.0], datas[loc.0], loc.1)?,
            };
        set_origin(&mut object, length, rank, arrival)?;
        caches.objects.insert(key.object_key(), object.clone());
        object
    };
    let symbols = cached_archive_symbols(&object, key.object_key(), caches.names, caches.symbols, gnu_mode);
    if !gnu_mode && !symbols.weak_indices.is_empty() {
        // A newly loaded weak alias replaces a lazy name, preventing later
        // references from queuing its earlier archive provider.
        symbols.weak_ids.get_or_init(|| {
            symbols
                .weak_indices
                .iter()
                .map(|&i| caches.names.intern(object.symbol_name(&object.symbols.at(i))))
                .collect()
        });
    }
    if let Some(gnu) = gnu {
        gnu.references_at(&symbols, loc.0, frontier.event());
    }
    walk.locs.push(Some(key));
    walk.summaries.push(symbols.clone());
    walk.objects.push(object.clone());
    Ok(Load::Object(object, symbols))
}

pub enum QueueLoad {
    Replayed(Arc<Parsed>),
    Claim(Arc<Parsed>),
    LoadedObject(Arc<Parsed>, Option<Fresh>),
}
impl From<QueueLoad> for Loaded {
    fn from(load: QueueLoad) -> Self {
        match load {
            QueueLoad::Replayed(parsed) | QueueLoad::Claim(parsed) => parsed.into(),
            QueueLoad::LoadedObject(parsed, fresh) => Self { parsed, fresh },
        }
    }
}

/// The short import in `bytes`, the member at `loc`.
fn short_import(paths: &[PathBuf], loc: Member, bytes: &[u8]) -> Result<coff_archive::ShortImport> {
    let mut import = coff_archive::parse_short_import(bytes)?;
    import.library = bald_input_file_name::of_path(&paths[loc.0]).into_owned();
    import.member = loc;
    Ok(import)
}

/// The ID that stands for `import`'s own name, and the names that it defines when lld-link loads it for `reason`. Data
/// defines only its address slot: a plain reference to the name still needs a definition, which a later library can have.
fn imported_ids(
    import: &coff_archive::ShortImport,
    reason: usize,
    [public, indirect]: [usize; 2],
) -> (usize, Vec<usize>) {
    if import.import_type == coff_archive::IMPORT_TYPE_DATA {
        (indirect, vec![reason, indirect])
    } else {
        (public, vec![reason, public, indirect])
    }
}

/// The names `import` defines: its own, and its import address's.
fn import_names(import: &coff_archive::ShortImport) -> [Cow<'_, [u8]>; 2] {
    let name = import.name.as_slice();
    [name.into(), [b"__imp_", name].concat().into()]
}

/// `/verbose`: the member a name loads.
#[cold]
fn report_load(archive: &CachedArchive<'_>, path: &std::path::Path, offset: u64, name: &[u8]) {
    let member = archive.object_name(path, offset);
    let _ = writeln!(std::io::stderr(), "bald: loaded {member} for {}", bstr::BStr::new(name));
}

/// The lld-link walk's load: `loc`'s queue entry, as loaded before or now,
/// `entry` making a newly loaded object's, given what finds a name's ID; and
/// whether an object loaded now.
pub fn queue_load<'a>(
    par: &bald_par::Par,
    walk: &mut WalkMut<'_, 'a>,
    (inputs, caches): (&Inputs<'_, 'a>, &mut Caches<'_, '_, 'a>),
    entry: &ahead::MakeEntry<'_, 'a>,
    (loc, reason, frontier): (Member, usize, &Frontier<'_>),
) -> Result<QueueLoad> {
    if let Some(known) = walk.replay.get(&loc) {
        return Ok(QueueLoad::Replayed(known.clone()));
    }
    if let Some(load) = ahead::take(walk, (inputs, &mut *caches), loc, reason) {
        return Ok(load);
    }
    let loaded = load(par, walk, (inputs, &mut *caches), loc, reason, frontier)?;
    ahead::prepare(par, caches, entry, frontier)?;
    let mut remember = |parsed| {
        let parsed = Arc::new(parsed);
        walk.replay.insert(loc, Arc::clone(&parsed));
        parsed
    };
    Ok(match loaded {
        Load::Claim(symbols) => QueueLoad::Claim(remember(Parsed { symbols, ..Default::default() })),
        Load::Object(object, symbols) => {
            let parsed = entry(&object, &symbols, &mut |name| caches.names.intern(name));
            QueueLoad::LoadedObject(remember(parsed), None)
        }
    })
}

/// A member's name and bytes for a speculative parse, named as its load
/// names it; for a thin member (read only when `thin`), also its path and
/// unrewritten bytes, which its load then takes rather than read it again,
/// and the dependency notes that load makes.
enum SpeculativeMember<'a> {
    Embedded { name: String, bytes: &'a [u8] },
    Thin { name: String, parse_bytes: &'a [u8], input: ThinMember<'a> },
}

fn speculative_member<'a>(
    par: &bald_par::Par,
    archives: &FxHashMap<usize, CachedArchive<'a>>,
    paths: &[PathBuf],
    key: Member,
    thin: bool,
    context: &bald_input_load::InputContext<'a>,
    rewrite: Option<&MemberRewrite<'a>>,
) -> Option<SpeculativeMember<'a>> {
    let archive = archives.get(&key.0)?;
    match archive.member(key.1)? {
        coff_archive::Member::Coff(bytes) => {
            Some(SpeculativeMember::Embedded { name: archive.object_name(&paths[key.0], key.1), bytes })
        }
        coff_archive::Member::Thin(_) if thin => {
            let (path, name) = archive.thin_member(&paths[key.0], key.1)?;
            let (raw, deferred) =
                context.dependency_ledger().deferring(|| bald_input_load::mmap_input(par, context, &path));
            let raw = raw.ok()?;
            Some(SpeculativeMember::Thin {
                name,
                parse_bytes: rewrite.and_then(|rewrite| rewrite(raw)).unwrap_or(raw),
                input: ThinMember { path, bytes: raw, deferred },
            })
        }
        coff_archive::Member::Thin(_) | coff_archive::Member::Import(_) | coff_archive::Member::Meta => None,
    }
}

/// A speculative parse's traversal: each member it reaches is parsed as a
/// job of its own, which spawns the members that one reaches first.
struct Reach<'r, P, T, V> {
    parse: &'r P,
    /// Members parsed before this traversal.
    cached: &'r FxHashMap<ObjectKey, V>,
    /// Members considered for reading ahead, each spawned only once.
    speculated: &'r bald_par::Mutex<FxHashSet<Member>>,
    parsed: &'r bald_par::Mutex<Vec<T>>,
}

impl<P, T, V> Clone for Reach<'_, P, T, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<P, T, V> Copy for Reach<'_, P, T, V> {}

impl<'r, P, T, V> Reach<'r, P, T, V>
where
    P: Fn(&bald_par::Par, MemberKey) -> Option<(T, Vec<Member>)> + Sync,
    T: Send,
    V: Sync,
{
    fn visit<'s>(self, par: &bald_par::Par, scope: bald_par::Scope<'_, 's>, key: Member)
    where
        'r: 's,
    {
        let Some(key) = MemberKey::new(key) else { return };
        if self.cached.contains_key(&key.object_key()) {
            return;
        }
        let Some((parsed, next)) = (self.parse)(par, key) else {
            return;
        };
        self.parsed.with(|all| all.push(parsed));
        let next: Vec<_> =
            self.speculated.with(|speculated| next.into_iter().filter(|&key| speculated.insert(key)).collect());
        for key in next {
            scope.spawn(move |par, scope| self.visit(par, scope, key));
        }
    }
}

fn set_origin(
    object: &mut ParsedCoff<'_>,
    length: u32,
    rank: u32,
    arrival: Option<bald_pe_extract_scan::providers::LoadOrder>,
) -> Result<()> {
    if object.origin.archive_name_len() != length
        || object.origin.rank() != rank
        || !object.origin.extracted()
        || arrival.is_some_and(|order| object.origin.load_order() != order.get())
    {
        let mut origin = object.origin.with_archive_name_len(length).with_rank(rank).with_extracted();
        if let Some(arrival) = arrival {
            origin =
                origin.try_with_load_order(arrival.get() as usize, true).context("PE load order exceeds 31 bits")?;
        }
        Arc::make_mut(object).origin = origin;
    }
    Ok(())
}

/// The command line's objects, then the last pass's members in load order.
/// Only objects appear in `at`. Count the first stage in that same walk so
/// imports contribute to neither the object order nor the stage boundary.
/// No order if the objects are in it already.
pub fn selected_objects(
    locations: &[Option<MemberKey>],
    selection: &[(usize, u64)],
    stage_one: usize,
) -> (Option<Vec<usize>>, usize) {
    // Mostly they are in order already, each member loaded once.
    let first = locations.iter().position(Option::is_some).unwrap_or(locations.len());
    let (mut next, mut early) = (first, first);
    for (index, loc) in selection.iter().enumerate() {
        if locations.get(next).copied().flatten().is_some_and(|key| key.location() == *loc) {
            next += 1;
            early += usize::from(index < stage_one);
        }
    }
    if next == locations.len() {
        return (None, early);
    }
    let mut at = rustc_hash::FxHashMap::default();
    for (index, loc) in locations.iter().enumerate() {
        if let Some(loc) = loc {
            at.insert(loc.location(), index);
        }
    }
    let mut kept: Vec<_> = (0..locations.len()).filter(|&i| locations[i].is_none()).collect();
    let (early, late) = selection.split_at(stage_one);
    let position = |loc: &(usize, u64)| at.get(loc).copied();
    kept.extend(early.iter().filter_map(position));
    let boundary = kept.len();
    kept.extend(late.iter().filter_map(position));
    (Some(kept), boundary)
}

#[test]
fn selection_counts_only_objects_before_the_late_roots() {
    let locations = [None, MemberKey::new((2, 8)), MemberKey::new((1, 0)), MemberKey::new((2, 16))];
    // An import, the /START-LIB object, another import, then a late object.
    // The old pass's member at (2, 16) is absent from the final selection.
    let selection = [(3, 8), (1, 0), (3, 16), (2, 8)];
    for (stage, count) in [1, 1, 2, 2, 3].into_iter().enumerate() {
        assert_eq!(selected_objects(&locations, &selection, stage), (Some(vec![0, 2, 1]), count));
    }
}
