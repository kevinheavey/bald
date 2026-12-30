//! lld-link's selection order, as its one task queue.
//!
//! A walk keeps a [`Checkpoint`] just before it parses the first member that
//! names a library not loaded yet: a later round, which reads that library,
//! walks exactly as this one did until then, and resumes there.
//!
//! lld-link reads its command-line inputs first in, first out. Parsing an
//! object defines its names and, for a reference to a name some library
//! already read provides, queues that member; the libraries its directives
//! name are queued after. Reading a library makes its names available, the
//! first library read keeping a name, and queues the member of every name
//! then undefined, in symbol-table order. Once the queue drains it reads the
//! command line's `/DEFAULTLIB`s; then it adds the entry point, load-config
//! and export roots, gives names still undefined the `/ALTERNATENAME`
//! fallbacks that the objects loaded so far declare and that something
//! defines or a library read provides, and drains the queue again, until no
//! fallback is new: a library read later fetches nothing for such a name.
//!
//! Which members load can depend on this order, which archive-index order
//! does not follow: a later library can define a name an earlier member
//! needs first, and a fallback set before a library is read keeps it out.
use anyhow::Result;
use bald_archive_extract::{Frontier, IdState};
use bald_pe_extract_fresh::{
    Fresh,
    rounds::{Alternate, FallbackRound, Rounds},
};
use bald_pe_extract_level::providers::{Member, Providers};
use bald_pe_extract_level::{Names, Turn};
use bald_pe_extract_selection::{Banned, Queue, Selection, Task};
use bald_pe_extract_steps::{Inputs, Parsed, Step, weak_ids};
use bald_pe_extract_types::ArchiveSymbols;
use bald_pe_library_index::LibraryIndex;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::sync::Arc;

type LateExports = FxHashMap<Member, Vec<usize>>;

#[derive(Clone)]
pub struct Walk<'s> {
    pub symbol_count: usize,
    /// Names defined before any input is read (claims, scripts).
    pub defined: Vec<usize>,
    pub command_line: Vec<Step<'s>>,
    /// The command line's own `/DEFAULTLIB`s, read once the queue drains.
    pub deferred_libraries: &'s [usize],
    /// The entry point, load-config, export and runtime roots.
    pub stage_two: &'s [usize],
    /// Whether fallbacks apply: not while default libraries may follow.
    pub fallbacks: bool,
    /// Fetches not to make: a member for a name a command-line object
    /// defines as well, where loading it would be a duplicate-symbol error.
    pub banned: &'s Banned,
    /// What members loaded after the late roots export: referenced when the
    /// queue next drains, before that round's fallbacks.
    pub late_exports: &'s LateExports,
}

/// A member's queue entry, with the names it is known to add if that was
/// worked out.
pub struct Loaded {
    pub parsed: Arc<Parsed>,
    pub fresh: Option<Fresh>,
}

impl From<Arc<Parsed>> for Loaded {
    fn from(parsed: Arc<Parsed>) -> Self {
        Self { parsed, fresh: None }
    }
}

/// Loads the members a walk selects.
pub trait Load {
    type Loaded: Into<Loaded>;

    /// Load `member` for the name `reason`.
    fn load(&mut self, member: Member, reason: &usize, frontier: &Frontier<'_>) -> Result<Self::Loaded>;

    /// Load the first of `members` (each with its name) as [`Load::load`]
    /// would one after another: as many as are ready, up to one that has
    /// anti-dependencies or, if `stop`, requests a library not loaded yet.
    fn load_run(&mut self, _members: &[(Member, usize)], _stop: bool) -> Vec<Loaded> {
        Vec::new()
    }
}

impl<L: Into<Loaded>, F: FnMut(Member, &usize, &Frontier<'_>) -> Result<L>> Load for F {
    type Loaded = L;
    fn load(&mut self, member: Member, reason: &usize, frontier: &Frontier<'_>) -> Result<L> {
        self(member, reason, frontier)
    }
}

/// The libraries queued next to each other.
fn next_libraries(tasks: &VecDeque<Task<'_>>) -> Vec<usize> {
    let mut slots = Vec::new();
    for task in tasks {
        let Task::Library(slot) = *task else { break };
        slots.push(slot);
    }
    slots
}

/// Read `libraries`, whose turns follow each other, by every worker, if
/// they are large and none has an ARM64EC function. Until the last one is
/// read, only these change what is provided, and the fetches wait.
fn read_libraries<'n>(
    queue: &mut Queue<'_>,
    par: &bald_par::Par,
    libraries: &[(usize, &LibraryIndex)],
    name: &impl Fn(usize, usize) -> &'n [u8],
) -> bool {
    let (lists, starts, total) = entries_of(libraries);
    let Selection { state, lazy, .. } = &mut queue.selection;
    let known = lazy.names();
    if total < 1 << 17
        || !par.iter(libraries).all(|(_, library)| library.pairs.is_empty() && all_fit(&library.entries, known))
    {
        return false;
    }
    let open = |id| !state.is_defined(id) && !lazy.provides(id);
    let Some(first) = bald_pe_extract_fresh::first_entries(par, &lists, known, open) else { return false };
    let member = |entry: u32| {
        let library = starts.partition_point(|&start| start <= entry as usize) - 1;
        lists[library][entry as usize - starts[library]].1
    };
    let mut fetches = lazy.provide_all(par, &first, &member, &|id| state.referenced_undefined(id));
    par.sort_unstable(&mut fetches);
    queue_fetches(queue, libraries, &starts, &fetches, name);
    true
}

/// The names of a library, each with its member.
type Entries<'i> = &'i [(usize, Member)];

/// The entries of each library, the place of its first among all of them, and how many there are.
fn entries_of<'i>(libraries: &[(usize, &'i LibraryIndex)]) -> (Vec<Entries<'i>>, Vec<usize>, usize) {
    let (mut lists, mut starts) = (Vec::with_capacity(libraries.len()), Vec::with_capacity(libraries.len()));
    let mut total = 0;
    for (_, library) in libraries {
        lists.push(&library.entries[..]);
        starts.push(total);
        total = library.entries.len().saturating_add(total);
    }
    (lists, starts, total)
}

/// Queue `fetches`, each the place of an entry among those of all `libraries`, and its name.
fn queue_fetches<'n>(
    queue: &mut Queue<'_>,
    libraries: &[(usize, &LibraryIndex)],
    starts: &[usize],
    fetches: &[(u32, usize)],
    name: &impl Fn(usize, usize) -> &'n [u8],
) {
    let mut next = 0;
    for (at, &(slot, library)) in libraries.iter().enumerate() {
        let start = starts[at];
        let end = start + library.entries.len();
        let mut own = Vec::new();
        while let Some(&(entry, id)) = fetches.get(next)
            && (entry as usize) < end
        {
            let at = entry as usize - start;
            own.push((at, id, library.entries[at].1));
            next += 1;
        }
        queue.fetch_all(slot, library, own, name);
    }
}

/// Whether each name is below `known`, and each member packs.
fn all_fit(entries: &[(usize, Member)], known: usize) -> bool {
    for &(id, member) in entries {
        if id >= known || !Providers::packs(member) {
            return false;
        }
    }
    true
}

/// Take the libraries queued next together, if they are large. `single` is how many are still to be read one by one.
fn take_libraries<'i, 'n>(
    queue: &mut Queue<'_>,
    par: &bald_par::Par,
    (index, name): &(impl Fn(usize) -> Option<&'i LibraryIndex>, impl Fn(usize, usize) -> &'n [u8]),
    single: &mut usize,
) -> bool {
    if *single > 0 {
        *single -= 1;
        return false;
    }
    if !matches!(queue.tasks.front(), Some(Task::Library(_))) || !matches!(queue.tasks.get(1), Some(Task::Library(_))) {
        return false;
    }
    let slots = next_libraries(&queue.tasks);
    let mut libraries = Vec::new();
    for &slot in &slots {
        if let Some(library) = index(slot) {
            libraries.push((slot, library));
        }
    }
    if read_libraries(queue, par, &libraries, name) {
        queue.tasks.drain(..slots.len());
        return true;
    }
    *single = slots.len() - 1;
    false
}

/// Members queued next to each other.
struct Run {
    /// Those not loaded yet, each with its name.
    members: Vec<(Member, usize)>,
    /// The place of each of those in the queue.
    places: Vec<usize>,
    /// The names that others are queued for, each with how many of `members` go before.
    repeats: Vec<(usize, usize)>,
    tasks: usize,
}

impl Run {
    /// The next ones of the queue, which `pulled` then has.
    fn of(tasks: &VecDeque<Task<'_>>, pulled: &mut FxHashSet<Member>, banned: &Banned) -> Self {
        let mut run = Self { members: Vec::new(), places: Vec::new(), repeats: Vec::new(), tasks: 0 };
        for (at, task) in tasks.iter().enumerate() {
            let Task::Member(member, reason) = *task else { break };
            if !banned.contains(&(member, reason)) {
                if pulled.insert(member) {
                    run.members.push((member, reason));
                    run.places.push(at);
                } else {
                    run.repeats.push((run.members.len(), reason));
                }
            }
            run.tasks = at + 1;
        }
        run
    }

    /// Keep only the first `count` members and what is queued before the next one.
    fn cut(&mut self, count: usize, pulled: &mut FxHashSet<Member>) {
        for (member, _) in &self.members[count..] {
            pulled.remove(member);
        }
        self.members.truncate(count);
        if let Some(&place) = self.places.get(count) {
            self.tasks = place;
        }
        self.repeats.truncate(self.repeats.partition_point(|&(before, _)| before <= count));
    }
}

/// Whether some name depends on another, which is rare.
fn depends(selection: &Selection) -> bool {
    !selection.ec_functions.is_empty() || !selection.anti_dependencies.is_empty()
}

/// Take the members queued next together, if there are many and they were
/// read ahead. Whether any was taken; `stop` is [`Load::load_run`]'s.
fn take_run(
    queue: &mut Queue<'_>,
    par: &bald_par::Par,
    load: &mut impl Load,
    (banned, late_exports): (&Banned, &LateExports),
    stop: bool,
) -> bool {
    const MIN_MEMBERS: usize = 256;
    if rayon::current_num_threads() == 1 || depends(&queue.selection) {
        return false;
    }
    let mut run = Run::of(&queue.tasks, &mut queue.selection.pulled, banned);
    let few = run.members.len() < MIN_MEMBERS;
    let loaded = if few { Vec::new() } else { load.load_run(&run.members, stop) };
    if loaded.len() < MIN_MEMBERS {
        queue.single = if few { run.tasks } else { queue.patience };
        queue.patience = (queue.patience * 2).min(1 << 12);
    }
    run.cut(loaded.len(), &mut queue.selection.pulled);
    if loaded.is_empty() {
        return false;
    }
    take_loaded(queue, par, &run, &loaded, late_exports);
    true
}

/// Take the queue's first tasks, `run`, whose members are `loaded`.
fn take_loaded(queue: &mut Queue<'_>, par: &bald_par::Par, run: &Run, loaded: &[Loaded], late_exports: &LateExports) {
    queue.tasks.drain(..run.tasks);
    queue.selection.fetched += run.tasks;
    let at = |at: usize| (&*loaded[at].parsed, loaded[at].fresh.as_ref(), Some(run.members[at].1));
    let suspects = take_turns(queue, par, loaded.len(), at, &run.repeats);
    let selection = &mut queue.selection;
    for at in suspects {
        selection.suspects.push(run.members[at]);
    }
    for &(member, _) in &run.members {
        selection.order.push(member);
        if let Some(exports) = late_exports.get(&member) {
            selection.exports.extend_from_slice(exports);
        }
    }
}

/// The command line's objects queued next, with what each adds, if that is known.
fn next_objects<'s>(tasks: &mut VecDeque<Task<'s>>) -> Vec<(&'s Parsed, Fresh)> {
    let mut objects = Vec::new();
    while let Some(Task::Object(parsed, Some(_))) = tasks.front()
        && parsed.anti_dependencies.is_empty()
    {
        if let Some(Task::Object(parsed, Some(fresh))) = tasks.pop_front() {
            objects.push((parsed, fresh));
        }
    }
    objects
}

/// Take the command line's objects queued next together, if they are many.
fn take_objects(queue: &mut Queue<'_>, par: &bald_par::Par) -> bool {
    const MIN_OBJECTS: usize = 256;
    // Only large links have what each adds worked out.
    if !matches!(queue.tasks.get(MIN_OBJECTS), Some(Task::Object(_, Some(_))))
        || rayon::current_num_threads() == 1
        || depends(&queue.selection)
    {
        return false;
    }
    let objects = next_objects(&mut queue.tasks);
    if objects.is_empty() {
        return false;
    }
    let listed = &mut queue.selection.by_command_line;
    for (_, fresh) in &objects {
        for &id in &fresh.defined {
            let id = id as usize;
            if id >= listed.len() {
                listed.resize(id + 1, false);
            }
            listed[id] = true;
        }
    }
    take_turns(queue, par, objects.len(), |at| (objects[at].0, Some(&objects[at].1), None), &[]);
    true
}

/// What the walk takes from a file loaded for `reason`: its names, or those new to the walk.
fn turn<'p>(symbols: &'p ArchiveSymbols, fresh: Option<&'p Fresh>, reason: Option<usize>) -> Turn<'p> {
    let weak = weak_ids(symbols);
    match fresh {
        Some(new) => Turn { reason, defined: Names::New(&new.defined), weak, undefined: Names::New(&new.undefined) },
        None => Turn { reason, defined: Names::All(&symbols.defined), weak, undefined: Names::All(&symbols.undefined) },
    }
}

/// Define and reference what each of `count` parses does, in order: its
/// symbols, those new to the walk if worked out, and the name it was
/// loaded for (see [`Self::parse`]). `repeats` are the names that members
/// loaded already were queued for, each with how many parses go before.
/// Returns which were loaded for a name of the command line's objects.
fn take_turns<'p>(
    queue: &mut Queue<'_>,
    par: &bald_par::Par,
    count: usize,
    parse: impl Fn(usize) -> (&'p Parsed, Option<&'p Fresh>, Option<usize>) + Sync,
    repeats: &[(usize, usize)],
) -> Vec<usize> {
    // Each one's turn, and whether it does more than that says.
    let listed: Vec<(Turn<'_>, bool)> = (par.into_iter(0..count).with_min_len(32))
        .map(|at| {
            let (parsed, fresh, reason) = parse(at);
            let Parsed { libraries, alternates, suppresses, .. } = parsed;
            let more = !(libraries.is_empty() && alternates.is_empty() && suppresses.is_empty());
            (turn(&parsed.symbols, fresh, reason), more)
        })
        .collect();
    let (mut turns, mut more) = (Vec::with_capacity(count), Vec::with_capacity(count));
    for (turn, directs) in listed {
        turns.push(turn);
        more.push(directs);
    }
    let Selection { state, lazy, by_command_line, missed, .. } = &mut queue.selection;
    let found = bald_pe_extract_level::take(par, (&mut *state, lazy), by_command_line, &turns, repeats);
    for &id in &found.claims {
        state.claim(id);
    }
    missed.extend(found.missed);
    let mut next = 0;
    for (at, &end) in found.ends.iter().enumerate() {
        if more[at] {
            while let Some(&(place, id, member)) = found.fetches.get(next)
                && place < end
            {
                queue.fetch(id, member);
                next += 1;
            }
            queue.add_directives(parse(at).0);
        }
    }
    for &(_, id, member) in &found.fetches[next..] {
        queue.fetch(id, member);
    }
    found.suspects
}

/// What a walk selected.
pub struct Outcome {
    /// The selected members, in load order.
    pub order: Vec<Member>,
    pub state: IdState,
    /// Names referenced while no library read provided them: a library added
    /// later would have fetched for them.
    pub missed: Vec<usize>,
    /// Members loaded for a name a command-line object defined meanwhile,
    /// with that name: lld-link reports a duplicate if neither is a COMDAT
    /// (LLD #31950), where link.exe, reading objects first, loads neither.
    pub suspects: Vec<(Member, usize)>,
    /// The `/INCLUDEOPTIONAL` names fetched, which stay in the image. One
    /// may also be an export's, whose member loads for both.
    pub optional: FxHashSet<usize>,
    /// How many of `order` loaded before the entry point and the other late roots.
    pub stage_one: usize,
}

/// A walk after its first stage, before the late roots: a later pass over the
/// same inputs that only adds roots continues here. The queue is empty then.
#[derive(Clone)]
pub struct Stage {
    inputs: Inputs,
    selection: Selection,
}

/// Only the fallback round can resume with aliases and unfinished work.
#[derive(Clone)]
enum Point {
    Initial,
    Deferred,
    Fallback { stage_one: usize, aliased: FxHashSet<usize>, round: FallbackRound },
}

/// A walk's queue just before it parsed a member that requests a library
/// not loaded yet, up to its first fallback round, with what it read.
#[derive(Clone)]
pub struct Checkpoint {
    inputs: Inputs,
    point: Point,
    /// The member, loaded but not parsed, and the name it was loaded for.
    member: (Member, usize),
    tasks: Vec<(Member, usize)>,
    libraries: Vec<(usize, usize)>,
    selection: Selection,
}

impl Checkpoint {
    /// Whether the walk stopped after the late roots, which a [`Stage`] of it
    /// then holds for: libraries added since are read later.
    pub fn is_late(&self) -> bool {
        matches!(self.point, Point::Fallback { .. })
    }
    /// The member the walk stopped at.
    pub fn member(&self) -> Member {
        self.member.0
    }
}

/// The queue now, for `member`'s parse to resume from; none while a
/// command-line object waits, which the checkpoint cannot hold.
fn checkpoint_at(
    queue: &Queue<'_>,
    par: &bald_par::Par,
    inputs: &Inputs,
    point: &Point,
    member: (Member, usize),
) -> Option<Checkpoint> {
    let Queue { tasks: queued, selection, .. } = queue;
    let (mut tasks, mut libraries) = (Vec::new(), Vec::new());
    for (at, task) in queued.iter().enumerate() {
        match *task {
            Task::Object(..) | Task::Imports(_) | Task::Loaded(..) => return None,
            Task::Library(slot) => libraries.push((at, slot)),
            Task::Member(member, reason) => tasks.push((member, reason)),
        }
    }
    Some(Checkpoint {
        inputs: inputs.clone(),
        point: point.clone(),
        member,
        tasks,
        libraries,
        selection: selection.copy(par, 0),
    })
}

/// Restore all selection state, retaining space for names interned since
/// the checkpoint. Only the tasks need their original order reconstructed.
fn restore(queue: &mut Queue<'_>, saved: Checkpoint) -> (Point, usize) {
    let Checkpoint { inputs: _, point, member: (_, reason), tasks, libraries, selection } = saved;
    let Queue { tasks: queued, selection: current, .. } = queue;
    let names = current.lazy.names();
    let command_line_names = current.by_command_line.len();
    *current = selection;
    current.lazy.grow_to(names);
    current.by_command_line.resize(command_line_names.max(current.by_command_line.len()), false);
    let mut tasks = tasks.into_iter();
    let mut libraries = libraries.into_iter().peekable();
    queued.clear();
    loop {
        if libraries.peek().is_some_and(|&(at, _)| at == queued.len()) {
            let (_, slot) = libraries.next().expect("peeked");
            queued.push_back(Task::Library(slot));
        } else if let Some((member, reason)) = tasks.next() {
            queued.push_back(Task::Member(member, reason));
        } else {
            break;
        }
    }
    queued.extend(libraries.map(|(_, slot)| Task::Library(slot)));
    (point, reason)
}

/// Run the queue; `index` lists a library's names (if any) with each one's member,
/// `name` gives the name at a position of a library's archive index, and
/// `load` parses a member.
pub fn walk<'s, 'i, 'n, L: Into<Loaded>>(
    par: &bald_par::Par,
    walk: Walk<'s>,
    lookups: (impl Fn(usize) -> Option<&'i LibraryIndex>, impl Fn(usize, usize) -> &'n [u8]),
    load: impl FnMut(Member, &usize, &Frontier<'_>) -> Result<L>,
) -> Result<Outcome> {
    Ok(walk_with_optional(par, walk, &[], lookups, load, None, None)?.0)
}

/// [`walk`] with `/INCLUDEOPTIONAL` roots: like lld-link, each round fetches
/// those a read library provides after setting that round's fallbacks, so a
/// fallback's member loads first.
///
/// `resume` continues an earlier round's [`Checkpoint`], with the member it
/// stopped at as this round parses it, if this walk's first stage reads the
/// same inputs; the caller's state must be as it was there, and no library
/// new since may be one an object loaded before that member requests.
/// Returns this walk's own checkpoint, if it took one.
///
/// `stage` keeps this walk's state after its first stage for a later pass, or
/// has an earlier pass's to continue from; the caller's state must have
/// changed only by that pass's loads.
pub fn walk_with_optional<'s, 'i, 'n>(
    par: &bald_par::Par,
    walk: Walk<'s>,
    optional: &[usize],
    (index, name): (impl Fn(usize) -> Option<&'i LibraryIndex>, impl Fn(usize, usize) -> &'n [u8]),
    mut load: impl Load,
    resume: Option<(Checkpoint, Arc<Parsed>)>,
    stage: Option<&mut Option<Stage>>,
) -> Result<(Outcome, Option<Checkpoint>)> {
    let Walk { symbol_count, defined, command_line, deferred_libraries, stage_two, fallbacks, banned, late_exports } =
        walk;
    let inputs =
        Inputs::of(par, (&defined, &command_line, deferred_libraries, banned), (stage_two, optional, fallbacks));
    let resume = resume.filter(|(saved, _)| inputs.reach(&saved.inputs, saved.is_late()));
    let mut queue = Queue {
        tasks: VecDeque::new(),
        single: 0,
        patience: 64,
        selection: Selection {
            state: IdState::new(symbol_count)?,
            lazy: Providers::new(par, symbol_count),
            read: FxHashSet::default(),
            pulled: FxHashSet::default(),
            order: Vec::new(),
            fetching: Vec::new(),
            fetched: 0,
            missed: Vec::new(),
            by_command_line: vec![false; symbol_count],
            suspects: Vec::new(),
            optional: FxHashSet::default(),
            exports: Vec::new(),
            declared: Vec::new(),
            declares: FxHashSet::default(),
            anti_dependencies: FxHashSet::default(),
            ec_functions: FxHashMap::default(),
        },
    };
    // A member that exports would have had its exports referenced.
    let from = stage.as_deref().and_then(Option::as_ref).filter(|kept| {
        resume.is_none()
            && inputs.reach(&kept.inputs, false)
            && !kept.selection.order.iter().any(|member| late_exports.contains_key(member))
    });
    let continued = from.is_some();
    if let Some(kept) = from {
        queue.selection = kept.selection.copy(par, queue.selection.lazy.names());
    } else {
        queue.selection.state.add_definitions(defined)?;
    }
    let mut drain = Drain {
        par,
        load: &mut load,
        lookups: (index, name),
        banned,
        late_exports,
        inputs: &inputs,
        checkpoint: None,
        tried: false,
    };
    let late = match resume {
        Some((saved, parsed)) => {
            let (point, reason) = restore(&mut queue, saved);
            queue.parse::<false>(&parsed, None)?;
            if !queue.selection.state.is_defined(reason) {
                queue.selection.state.claim(reason);
            }
            match point {
                Point::Initial => {
                    drain.first_stage(&mut queue, deferred_libraries)?;
                    None
                }
                Point::Deferred => {
                    drain.run(&mut queue, Some(&point))?;
                    None
                }
                Point::Fallback { stage_one, aliased, round } => Some((stage_one, aliased, round)),
            }
        }
        None if continued => None,
        None => {
            let fresh = ahead(par, &command_line, symbol_count);
            fill(&mut queue, command_line, fresh);
            drain.first_stage(&mut queue, deferred_libraries)?;
            None
        }
    };
    let kept = (stage.is_some() && !continued && late.is_none())
        .then(|| Stage { inputs: inputs.clone(), selection: queue.selection.copy(par, 0) });
    let stage_one = drain.later_rounds(&mut queue, stage_two, (fallbacks, optional), late)?;
    if let (Some(stage), Some(kept)) = (stage, kept) {
        *stage = Some(kept);
    }
    let Selection { order, state, mut missed, suspects, optional, .. } = queue.selection;
    // A name is missed once for each time something asks for it.
    par.sort_unstable(&mut missed);
    missed.dedup();
    Ok((Outcome { order, state, missed, suspects, optional, stage_one }, drain.checkpoint))
}

/// What each object of the command line adds to those before it, if they are large.
fn ahead(par: &bald_par::Par, command_line: &[Step<'_>], symbol_count: usize) -> Vec<Fresh> {
    let mut objects: Vec<&ArchiveSymbols> = Vec::new();
    for step in command_line {
        if let Step::Object(parsed) = step {
            objects.push(&parsed.symbols);
        }
    }
    Fresh::of_command_line(par, &objects, symbol_count)
}

/// Queue what the command line names, in its order. `fresh` is what each object adds, if worked out.
fn fill<'s>(queue: &mut Queue<'s>, command_line: Vec<Step<'s>>, fresh: Vec<Fresh>) {
    let mut fresh = fresh.into_iter();
    for step in command_line {
        queue.tasks.push_back(match step {
            Step::Object(parsed) => Task::Object(parsed, fresh.next()),
            Step::Imports(parsed) => Task::Imports(parsed),
            Step::Library(slot) => {
                queue.selection.read.insert(slot);
                Task::Library(slot)
            }
            Step::Loaded(member, parsed) => {
                queue.selection.pulled.insert(member);
                Task::Loaded(member, parsed)
            }
        });
    }
}

/// What the queue needs to run until it is empty.
struct Drain<'w, L, I, N> {
    par: &'w bald_par::Par,
    load: &'w mut L,
    /// A library's names, and the name at a position of its index.
    lookups: (I, N),
    banned: &'w Banned,
    late_exports: &'w LateExports,
    inputs: &'w Inputs,
    checkpoint: Option<Checkpoint>,
    /// Whether there was a member to keep a checkpoint at.
    tried: bool,
}

impl<'i, 'n, L: Load, I: Fn(usize) -> Option<&'i LibraryIndex>, N: Fn(usize, usize) -> &'n [u8]> Drain<'_, L, I, N> {
    /// `point`: where a run that may keep a checkpoint is.
    fn run(&mut self, queue: &mut Queue<'_>, point: Option<&Point>) -> Result<()> {
        // Libraries left of a run that is read one by one.
        let mut single = 0;
        loop {
            if self.take_many(queue, &mut single) {
                continue;
            }
            let Some(task) = queue.tasks.pop_front() else { return Ok(()) };
            match task {
                Task::Object(parsed, fresh) => queue.parse::<true>(parsed, fresh.as_ref())?,
                Task::Imports(parsed) => queue.parse::<false>(parsed, None)?,
                Task::Loaded(member, parsed) => {
                    queue.selection.order.push(member);
                    queue.parse::<false>(parsed, None)?;
                }
                Task::Library(slot) => {
                    if let Some(library) = (self.lookups.0)(slot) {
                        queue.read_library(slot, library, &self.lookups.1);
                    }
                }
                Task::Member(member, reason) => {
                    if queue.selection.begin_member(member, reason, self.banned) {
                        let Loaded { parsed, fresh } = self.load(queue, member, reason, point)?;
                        queue.finish_member(&parsed, fresh.as_ref(), reason)?;
                        self.note_exports(queue, member);
                    }
                }
            }
        }
    }

    /// Everything before the late roots: the files, then the libraries that they ask for by default.
    fn first_stage(&mut self, queue: &mut Queue<'_>, deferred_libraries: &[usize]) -> Result<()> {
        self.run(queue, Some(&Point::Initial))?;
        queue.queue_libraries(deferred_libraries);
        self.run(queue, Some(&Point::Deferred))
    }

    /// The late roots and all rounds over the fallbacks. `late` is a first round that was begun before.
    /// Returns how many members were loaded before the late roots.
    fn later_rounds(
        &mut self,
        queue: &mut Queue<'_>,
        stage_two: &[usize],
        (fallbacks, optional): (bool, &[usize]),
        late: Option<(usize, FxHashSet<usize>, FallbackRound)>,
    ) -> Result<usize> {
        // Fallbacks are set before the queue runs again, each round.
        let (stage_one, mut aliased, round) = match late {
            Some((stage_one, aliased, round)) => (stage_one, aliased, Some(round)),
            None => {
                queue.references(stage_two.iter().copied())?;
                (queue.selection.order.len(), FxHashSet::default(), None)
            }
        };
        self.settle(queue, &mut aliased, (fallbacks, optional), (stage_one, round))?;
        if fallbacks {
            self.follow_chains(queue, &mut aliased, optional)?;
        }
        Ok(stage_one)
    }

    /// Set fallbacks and run the queue again, until neither does anything.
    /// `round` is one that was begun before, and left to run.
    fn settle(
        &mut self,
        queue: &mut Queue<'_>,
        aliased: &mut FxHashSet<usize>,
        roots: (bool, &[usize]),
        (stage_one, mut round): (usize, Option<FallbackRound>),
    ) -> Result<()> {
        let mut first_round = true;
        let mut rounds = Rounds::default();
        loop {
            let progress = match round.take() {
                Some(begun) => begun,
                None => fallback_round(queue, aliased, roots, &mut rounds)?,
            };
            let point = first_round.then(|| Point::Fallback { stage_one, aliased: aliased.clone(), round: progress });
            self.run(queue, point.as_ref())?;
            first_round = false;
            if progress.settled() {
                return Ok(());
            }
        }
    }

    /// Then, where lld-link would leave a name undefined (LLD #159669), follow
    /// a chain of fallbacks to one that resolves, as link.exe does.
    fn follow_chains(
        &mut self,
        queue: &mut Queue<'_>,
        aliased: &mut FxHashSet<usize>,
        optional: &[usize],
    ) -> Result<()> {
        let mut rounds = Rounds::default();
        let mut chains = Chains::default();
        loop {
            if !queue.selection.begin(&mut rounds) {
                chains = Chains::new(&rounds.declared);
            }
            let new = chain_round(queue, aliased, &mut chains, &mut rounds)?;
            if !new && queue.selection.exports.is_empty() {
                return Ok(());
            }
            reference_exports(queue)?;
            reference_optional(queue, optional)?;
            rounds.quiet = queue.tasks.is_empty();
            self.run(queue, None)?;
        }
    }

    /// Take several tasks at once by every worker, if there are many. Whether any was taken.
    fn take_many(&mut self, queue: &mut Queue<'_>, single: &mut usize) -> bool {
        self.take_members(queue)
            || take_objects(queue, self.par)
            || take_libraries(queue, self.par, &self.lookups, single)
    }

    fn take_members(&mut self, queue: &mut Queue<'_>) -> bool {
        if queue.single > 0 {
            queue.single -= 1;
            return false;
        }
        matches!(queue.tasks.front(), Some(Task::Member(..)))
            && take_run(queue, self.par, self.load, (self.banned, self.late_exports), !self.tried)
    }

    /// Load a member, and keep a checkpoint before it is parsed if it is the
    /// first to request a library that isn't loaded.
    fn load(&mut self, queue: &Queue<'_>, member: Member, reason: usize, point: Option<&Point>) -> Result<Loaded> {
        let selection = &queue.selection;
        let frontier = selection.state.frontier(&selection.fetching[selection.fetched..], 0);
        let loaded = self.load.load(member, &reason, &frontier)?.into();
        // Only the first such member: its caller keeps its loads there.
        if loaded.parsed.requests_unloaded && !std::mem::replace(&mut self.tried, true) {
            self.checkpoint =
                point.and_then(|point| checkpoint_at(queue, self.par, self.inputs, point, (member, reason)));
        }
        Ok(loaded)
    }

    fn note_exports(&self, queue: &mut Queue<'_>, member: Member) {
        if let Some(exports) = self.late_exports.get(&member) {
            queue.selection.exports.extend(exports);
        }
    }
}

/// Set the fallbacks that lead to a name that is there. Whether any was new.
fn chain_round(
    queue: &mut Queue<'_>,
    aliased: &mut FxHashSet<usize>,
    chains: &mut Chains,
    rounds: &mut Rounds,
) -> Result<bool> {
    rounds.next(|from, to| {
        if !queue.selection.state.referenced_undefined(from)
            || aliased.contains(&from)
            // Its library member is on the way.
            || queue.selection.lazy.provides(from)
            || !chains.resolve(&queue.selection, to)
        {
            return Ok(false);
        }
        aliased.insert(from);
        queue.selection.lazy.settle(from);
        queue.reference(to)?;
        Ok(true)
    })
}

/// The fallback of each name, and whether each name followed leads to one that is there.
#[derive(Default)]
struct Chains {
    fallback: FxHashMap<usize, usize>,
    resolves: FxHashMap<usize, bool>,
}

impl Chains {
    fn new(declared: &[Alternate]) -> Self {
        let fallback = declared.iter().rev().map(|&(_, from, to)| (from, to)).collect();
        Self { fallback, resolves: FxHashMap::default() }
    }

    fn resolve(&mut self, selection: &Selection, name: usize) -> bool {
        let Self { fallback, resolves } = self;
        bald_pe_names::chains::end(resolves, name, false, |name| {
            if selection.alternate_target(name) {
                return Err(true);
            }
            fallback.get(&name).copied().ok_or(false)
        })
    }
}

/// One fallback round's settings: late exports, then fallbacks are set before the queue runs
/// again, then the optional roots. Whether a fallback was new, and whether
/// tasks are queued.
fn fallback_round(
    queue: &mut Queue<'_>,
    aliased: &mut FxHashSet<usize>,
    (fallbacks, optional): (bool, &[usize]),
    rounds: &mut Rounds,
) -> Result<FallbackRound> {
    queue.selection.begin(rounds);
    reference_exports(queue)?;
    // The names of the queued fetches, and how many tasks were read for them.
    let (mut fetching, mut read) = (FxHashSet::default(), 0);
    let new = rounds.next(|from, to| {
        if !fallbacks || !queue.selection.state.referenced_undefined(from) || aliased.contains(&from) {
            return Ok(false);
        }
        // A library read before the reference is about to define the name.
        fetching.extend(queue.tasks.range(read..).filter_map(|task| match task {
            Task::Member(_, id) => Some(*id),
            Task::Object(..) | Task::Imports(_) | Task::Library(_) | Task::Loaded(..) => None,
        }));
        read = queue.tasks.len();
        if fetching.contains(&from) {
            return Ok(false);
        }
        // Only to a fallback defined, available from a library read or
        // itself aliased (lld-link's resolveAlternateNames); later rounds
        // try the others again.
        queue.selection.lazy.grow_to(to + 1);
        if !(queue.selection.alternate_target(to) || aliased.contains(&to)) {
            return Ok(false);
        }
        aliased.insert(from);
        queue.selection.lazy.settle(from);
        queue.reference(to)?;
        Ok(true)
    })?;
    reference_optional(queue, optional)?;
    rounds.quiet = queue.tasks.is_empty();
    Ok(FallbackRound { discovered: new, pending: !rounds.quiet })
}

fn reference_exports(queue: &mut Queue<'_>) -> Result<()> {
    for id in std::mem::take(&mut queue.selection.exports) {
        queue.reference(id)?;
    }
    Ok(())
}

/// Fetch each of `optional` that is undefined and that a read library
/// provides; lld-link adds no reference for the others.
fn reference_optional(queue: &mut Queue<'_>, optional: &[usize]) -> Result<()> {
    for &id in optional {
        if !queue.selection.state.is_defined(id) && queue.selection.lazy.provider(id).is_some() {
            queue.selection.optional.insert(id);
            queue.reference(id)?;
        }
    }
    Ok(())
}

/// What differs between two walks' outcomes: the members selected and their
/// order, the names missed and suspect, the first stage, and the end state.
pub fn outcome_differs(a: &Outcome, b: &Outcome) -> Vec<&'static str> {
    let Outcome { order, state, missed, suspects, optional, stage_one } = a;
    [
        ("order", *order != b.order),
        ("state", !state.same(&b.state)),
        ("missed", *missed != b.missed),
        ("suspects", *suspects != b.suspects),
        ("optional roots", *optional != b.optional),
        ("stage one", *stage_one != b.stage_one),
    ]
    .into_iter()
    .filter_map(|(what, differs)| differs.then_some(what))
    .collect()
}
