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
use anyhow::{Context as _, Result};
use bald_archive_extract::{Frontier, IdState};
use bald_coff_directive_option::DirectiveOption;
use bald_pe_extract_types::{ArchiveSymbols, ParsedCoff, names::ArchiveNames};
use bald_pe_library_index::LibraryIndex;
use rustc_hash::FxHashSet;
use std::collections::VecDeque;
use std::sync::Arc;

type Member = (usize, u64);

/// A name's word in `Queue::lazy`: its provider, packed, and whether it is
/// settled; one word, as a separate table and flag cost the walk much time.
const SETTLED: u64 = 1 << 63;
/// A provider kept in `Queue::spilled`, at the index in the low bits.
const SPILLED: u64 = 1 << 62;
/// No library read provides the name.
const NONE: u64 = SETTLED - 1;
/// Below `SPILLED`, a provider is its slot above its offset's bits.
const OFFSET_BITS: u32 = 43;

/// An `/ALTERNATENAME` pair: a name's spelling, the name and its fallback.
pub type Alternate = (Arc<[u8]>, usize, usize);

/// `declared` in lld-link's order (a map by source name): its targets'
/// members load and initialize in it.
fn sorted(declared: &[Alternate]) -> Vec<Alternate> {
    let mut sorted = declared.to_vec();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    sorted.dedup_by(|a, b| a.0 == b.0);
    sorted
}

/// An object's symbols, the libraries it queues and fallbacks it declares.
#[derive(Clone, Default)]
pub struct Parsed {
    pub symbols: Arc<ArchiveSymbols>,
    pub libraries: Vec<usize>,
    pub alternates: Vec<Alternate>,
    /// Whether its directives name a library not loaded yet, which a later
    /// round may add.
    pub requests_unloaded: bool,
}

/// The `/ALTERNATENAME` pairs `object` declares, by symbol ID; `intern`
/// gives a name its ID, even one nothing else names (a chain's middle).
pub fn alternates(
    object: &ParsedCoff<'_>,
    symbols: &ArchiveSymbols,
    mut intern: impl FnMut(&[u8]) -> usize,
) -> Vec<Alternate> {
    (object.directive_values(DirectiveOption::AlternateName).filter(|_| symbols.alternate_names))
        .filter_map(|value| {
            let equal = value.iter().position(|&byte| byte == b'=')?;
            Some((Arc::from(&value[..equal]), intern(&value[..equal]), intern(&value[equal + 1..])))
        })
        .collect()
}

/// One command-line input, in command-line order.
#[derive(Clone, Copy)]
pub enum Step<'s> {
    /// An eager object.
    Object(&'s Parsed),
    /// An archive (or lazy object) slot.
    Library(usize),
}

#[derive(Clone)]
pub struct Walk<'s> {
    pub symbol_count: usize,
    /// Names defined before any input is read (imports, claims, scripts).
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
    pub banned: &'s FxHashSet<(Member, usize)>,
}

enum Task<'s> {
    Object(&'s Parsed),
    Library(usize),
    Member(Member, usize),
}

struct Queue<'s> {
    tasks: VecDeque<Task<'s>>,
    state: IdState,
    /// The provider of each name some read library defines, first read
    /// first, or `NONE`; `SETTLED` marks names a fetch is queued for, or
    /// that have a fallback: no fetch.
    lazy: Vec<u64>,
    /// Providers too large to pack.
    spilled: Vec<Member>,
    read: FxHashSet<usize>,
    pulled: FxHashSet<Member>,
    order: Vec<Member>,
    /// The names of queued member fetches, oldest at `fetched`, for
    /// speculative parsing ahead of the queue.
    fetching: Vec<usize>,
    fetched: usize,
    /// Names referenced while no library read provided them.
    missed: Vec<usize>,
    /// Names a command-line object defines.
    by_command_line: Vec<bool>,
    /// Members loaded for a name a command-line object defined meanwhile.
    suspects: Vec<(Member, usize)>,
    declared: Vec<Alternate>,
}

impl Queue<'_> {
    fn grow(&mut self, id: usize) {
        if id >= self.lazy.len() {
            self.lazy.resize(id + 1, NONE);
        }
    }

    fn settled(&self, id: usize) -> bool {
        self.lazy[id] & SETTLED != 0
    }

    fn settle(&mut self, id: usize) {
        self.grow(id);
        self.lazy[id] |= SETTLED;
    }

    /// Whether a read library provides `id`.
    fn provides(&self, id: usize) -> bool {
        self.lazy.get(id).is_some_and(|&word| word & !SETTLED != NONE)
    }

    /// Make `member` `id`'s provider, keeping whether `id` is settled.
    fn provide(&mut self, id: usize, (slot, offset): Member) {
        let packed = match u64::try_from(slot) {
            Ok(slot) if slot < SPILLED >> OFFSET_BITS && offset < 1 << OFFSET_BITS => (slot << OFFSET_BITS) | offset,
            _ => {
                self.spilled.push((slot, offset));
                SPILLED | (self.spilled.len() - 1) as u64
            }
        };
        self.lazy[id] = (self.lazy[id] & SETTLED) | packed;
    }

    /// A reference to `id`: fetch its provider if a read library has one.
    fn reference(&mut self, id: usize) -> Result<()> {
        if self.state.is_defined(id) {
            return Ok(());
        }
        self.state.reference(id)?;
        self.grow(id);
        if !self.settled(id) {
            if let Some(member) = self.provider(id) {
                self.lazy[id] |= SETTLED;
                self.fetching.push(id);
                self.tasks.push_back(Task::Member(member, id));
            } else {
                self.missed.push(id);
            }
        }
        Ok(())
    }

    fn parse(&mut self, parsed: &Parsed, command_line: bool) -> Result<()> {
        let symbols = &parsed.symbols;
        let weak = symbols.weak_ids.get().map_or(&[][..], Vec::as_slice);
        self.state.add_definitions(symbols.defined.iter().chain(weak).copied())?;
        if command_line {
            for &id in &symbols.defined {
                if id >= self.by_command_line.len() {
                    self.by_command_line.resize(id + 1, false);
                }
                self.by_command_line[id] = true;
            }
        }
        for &id in &symbols.undefined {
            self.reference(id)?;
        }
        for &library in &parsed.libraries {
            self.queue_library(library);
        }
        self.declared.extend_from_slice(&parsed.alternates);
        Ok(())
    }

    fn provider(&self, id: usize) -> Option<Member> {
        let word = self.lazy.get(id)? & !SETTLED;
        if word == NONE {
            None
        } else if word & SPILLED != 0 {
            Some(self.spilled[(word & !SPILLED) as usize])
        } else {
            Some(((word >> OFFSET_BITS) as usize, word & ((1 << OFFSET_BITS) - 1)))
        }
    }

    fn queue_library(&mut self, library: usize) {
        if self.read.insert(library) {
            self.tasks.push_back(Task::Library(library));
        }
    }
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
    /// How many of `order` loaded before the entry point and the other late roots.
    pub stage_one: usize,
}

/// Where in the walk a drain runs: the first stage's two drains (0, 1) or
/// the first fallback round's (2), with that round's state.
#[derive(Clone, Default)]
struct Point {
    stage: u8,
    /// Members loaded in the first stage, then the names aliased and whether
    /// the round set a fallback or had tasks queued.
    stage_one: usize,
    aliased: FxHashSet<usize>,
    new: bool,
    busy: bool,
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
    state: IdState,
    lazy: Vec<u64>,
    spilled: Vec<Member>,
    read: FxHashSet<usize>,
    pulled: FxHashSet<Member>,
    order: Vec<Member>,
    fetching: Vec<usize>,
    fetched: usize,
    missed: Vec<usize>,
    by_command_line: Vec<bool>,
    suspects: Vec<(Member, usize)>,
    declared: Vec<Alternate>,
}

impl Checkpoint {
    /// The member the walk stopped at.
    pub fn member(&self) -> Member {
        self.member.0
    }
}

/// What a first stage reads besides its libraries' names, which do not
/// change: the names defined ahead, the command line (each object's
/// symbols, the libraries it queues and its fallbacks), the command line's
/// `/DEFAULTLIB`s, and the fetches not to make.
#[derive(Clone, PartialEq)]
struct Inputs {
    defined: Vec<usize>,
    command_line: Vec<StepInput>,
    deferred: Vec<usize>,
    banned: Vec<(Member, usize)>,
    /// Read after the first stage: the late roots, optional roots, and
    /// whether fallbacks apply.
    late: (Vec<usize>, Vec<usize>, bool),
}

/// A first stage's inputs: names defined ahead, the command line, its
/// `/DEFAULTLIB`s and the fetches not to make.
type FirstInputs<'r, 's> = (&'r [usize], &'r [Step<'s>], &'r [usize], &'r FxHashSet<(Member, usize)>);

#[derive(Clone)]
enum StepInput {
    Object(Arc<ArchiveSymbols>, Vec<usize>, Vec<Alternate>),
    Library(usize),
}

impl PartialEq for StepInput {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Object(a, libraries, alternates), Self::Object(b, other_libraries, other_alternates)) => {
                // A round may rebuild a summary (the command line's, without
                // the delay-load helper), so compare what the walk reads.
                (Arc::ptr_eq(a, b)
                    || a.defined == b.defined && a.undefined == b.undefined && a.weak_ids.get() == b.weak_ids.get())
                    && libraries == other_libraries
                    && alternates == other_alternates
            }
            (Self::Library(a), Self::Library(b)) => a == b,
            _ => false,
        }
    }
}

impl Inputs {
    fn of((defined, command_line, deferred, banned): FirstInputs<'_, '_>, late: (&[usize], &[usize], bool)) -> Self {
        let command_line = (command_line.iter())
            .map(|step| match step {
                Step::Object(parsed) => {
                    StepInput::Object(parsed.symbols.clone(), parsed.libraries.clone(), parsed.alternates.clone())
                }
                Step::Library(slot) => StepInput::Library(*slot),
            })
            .collect();
        let mut banned: Vec<_> = banned.iter().copied().collect();
        banned.sort_unstable();
        let late = (late.0.to_vec(), late.1.to_vec(), late.2);
        Self { defined: defined.to_vec(), command_line, deferred: deferred.to_vec(), banned, late }
    }

    /// Whether a walk reading `self` reaches `point` as one reading `saved`.
    fn reach(&self, saved: &Self, point: &Point) -> bool {
        self.defined == saved.defined
            && self.command_line == saved.command_line
            && self.deferred == saved.deferred
            && self.banned == saved.banned
            && (point.stage < 2 || self.late == saved.late)
    }
}

impl Queue<'_> {
    /// The queue now, for `member`'s parse to resume from; none while a
    /// command-line object waits, which the checkpoint cannot hold.
    fn checkpoint(&self, inputs: &Inputs, point: &Point, member: (Member, usize)) -> Option<Checkpoint> {
        // Every field, named: a field added to the queue must be kept here.
        let Queue {
            tasks: queued,
            state,
            lazy,
            spilled,
            read,
            pulled,
            order,
            fetching,
            fetched,
            missed,
            by_command_line,
            suspects,
            declared,
        } = self;
        let (mut tasks, mut libraries) = (Vec::new(), Vec::new());
        for (at, task) in queued.iter().enumerate() {
            match *task {
                Task::Object(_) => return None,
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
            state: state.clone(),
            lazy: lazy.clone(),
            spilled: spilled.clone(),
            read: read.clone(),
            pulled: pulled.clone(),
            order: order.clone(),
            fetching: fetching.clone(),
            fetched: *fetched,
            missed: missed.clone(),
            by_command_line: by_command_line.clone(),
            suspects: suspects.clone(),
            declared: declared.clone(),
        })
    }

    /// Continue from `saved`; a later round may know more names.
    fn restore(&mut self, saved: Checkpoint) {
        // Every field of both, named: a field added to either must be
        // restored here.
        let Checkpoint {
            inputs: _,
            point: _,
            member: _,
            tasks,
            libraries,
            state,
            lazy,
            spilled,
            read,
            pulled,
            order,
            fetching,
            fetched,
            missed,
            by_command_line,
            suspects,
            declared,
        } = saved;
        let Queue {
            tasks: queued,
            state: queue_state,
            lazy: queue_lazy,
            spilled: queue_spilled,
            read: queue_read,
            pulled: queue_pulled,
            order: queue_order,
            fetching: queue_fetching,
            fetched: queue_fetched,
            missed: queue_missed,
            by_command_line: queue_by_command_line,
            suspects: queue_suspects,
            declared: queue_declared,
        } = self;
        let names = queue_lazy.len().max(lazy.len());
        *queue_lazy = lazy;
        queue_lazy.resize(names, NONE);
        let names = queue_by_command_line.len().max(by_command_line.len());
        *queue_by_command_line = by_command_line;
        queue_by_command_line.resize(names, false);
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
        *queue_state = state;
        *queue_spilled = spilled;
        *queue_read = read;
        *queue_pulled = pulled;
        *queue_order = order;
        *queue_fetching = fetching;
        *queue_fetched = fetched;
        *queue_missed = missed;
        *queue_suspects = suspects;
        *queue_declared = declared;
    }
}

/// Run the queue; `index` lists a library's names (if any) with each one's member,
/// `name` gives the name at a position of a library's archive index, and
/// `load` parses a member.
pub fn walk<'s, 'i, 'n>(
    walk: Walk<'s>,
    lookups: (impl Fn(usize) -> Option<&'i LibraryIndex>, impl Fn(usize, usize) -> &'n [u8]),
    load: impl FnMut(Member, &usize, &Frontier<'_>) -> Result<Arc<Parsed>>,
) -> Result<Outcome> {
    Ok(walk_with_optional(walk, &[], lookups, load, None)?.0)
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
pub fn walk_with_optional<'s, 'i, 'n>(
    walk: Walk<'s>,
    optional: &[usize],
    (index, name): (impl Fn(usize) -> Option<&'i LibraryIndex>, impl Fn(usize, usize) -> &'n [u8]),
    mut load: impl FnMut(Member, &usize, &Frontier<'_>) -> Result<Arc<Parsed>>,
    resume: Option<(Checkpoint, Arc<Parsed>)>,
) -> Result<(Outcome, Option<Checkpoint>)> {
    let Walk { symbol_count, defined, command_line, deferred_libraries, stage_two, fallbacks, banned } = walk;
    let inputs = Inputs::of((&defined, &command_line, deferred_libraries, banned), (stage_two, optional, fallbacks));
    let resume = resume.filter(|(saved, _)| inputs.reach(&saved.inputs, &saved.point));
    let mut queue = Queue {
        tasks: VecDeque::new(),
        state: IdState::new(symbol_count)?,
        lazy: vec![NONE; symbol_count],
        spilled: Vec::new(),
        read: FxHashSet::default(),
        pulled: FxHashSet::default(),
        order: Vec::new(),
        fetching: Vec::new(),
        fetched: 0,
        missed: Vec::new(),
        by_command_line: vec![false; symbol_count],
        suspects: Vec::new(),
        declared: Vec::new(),
    };
    queue.state.add_definitions(defined)?;
    let (mut checkpoint, mut tried) = (None, false);
    // `point`: where a drain that may keep a checkpoint runs.
    let mut drain = |queue: &mut Queue<'s>, point: Option<&Point>| -> Result<()> {
        while let Some(task) = queue.tasks.pop_front() {
            match task {
                Task::Object(parsed) => queue.parse(parsed, true)?,
                Task::Library(slot) => {
                    // Which names a library provides and fetches does not
                    // depend on its walk order (a repeated name keeps its
                    // first entry either way); the fetches' order does.
                    let Some(library) = index(slot) else { continue };
                    let mut fetches = Vec::new();
                    for (at, &(id, member)) in library.entries.iter().enumerate() {
                        queue.grow(id);
                        if queue.state.is_defined(id) || queue.provides(id) {
                            continue;
                        }
                        queue.provide(id, member);
                        if queue.state.referenced_undefined(id) && !queue.settled(id) {
                            queue.lazy[id] |= SETTLED;
                            fetches.push((at, id, member));
                        }
                    }
                    if !library.positions.is_empty() {
                        let name = |at: usize| name(slot, library.positions[at]);
                        fetches.sort_by(|a, b| name(a.0).cmp(name(b.0)));
                    }
                    for (_, id, member) in fetches {
                        queue.fetching.push(id);
                        queue.tasks.push_back(Task::Member(member, id));
                    }
                }
                Task::Member(member, reason) => {
                    queue.fetched += 1;
                    if banned.contains(&(member, reason)) {
                        continue;
                    }
                    if !queue.pulled.insert(member) {
                        if !queue.state.is_defined(reason) {
                            queue.state.claim(reason);
                        }
                        continue;
                    }
                    queue.order.push(member);
                    if queue.state.is_defined(reason) && queue.by_command_line.get(reason).is_some_and(|&b| b) {
                        queue.suspects.push((member, reason));
                    }
                    let frontier = queue.state.frontier(&queue.fetching[queue.fetched..], 0);
                    let parsed = load(member, &reason, &frontier)?;
                    // Only the first such member: its caller keeps its loads there.
                    if parsed.requests_unloaded && !std::mem::replace(&mut tried, true) {
                        checkpoint = point.and_then(|point| queue.checkpoint(&inputs, point, (member, reason)));
                    }
                    queue.parse(&parsed, false)?;
                    if !queue.state.is_defined(reason) {
                        queue.state.claim(reason);
                    }
                }
            }
        }
        Ok(())
    };
    let resumed = match resume {
        Some((saved, parsed)) => {
            let (point, (_, reason)) = (saved.point.clone(), saved.member);
            queue.restore(saved);
            queue.parse(&parsed, false)?;
            if !queue.state.is_defined(reason) {
                queue.state.claim(reason);
            }
            Some(point)
        }
        None => {
            for step in command_line {
                queue.tasks.push_back(match step {
                    Step::Object(parsed) => Task::Object(parsed),
                    Step::Library(slot) => {
                        queue.read.insert(slot);
                        Task::Library(slot)
                    }
                });
            }
            None
        }
    };
    let stage = resumed.as_ref().map(|point| point.stage);
    if stage.is_none_or(|stage| stage == 0) {
        drain(&mut queue, Some(&Point::default()))?;
        for &library in deferred_libraries {
            queue.queue_library(library);
        }
    }
    if stage.is_none_or(|stage| stage <= 1) {
        drain(&mut queue, Some(&Point { stage: 1, ..Point::default() }))?;
    }
    // Fallbacks are set before the queue runs again, each round; a queued
    // fetch still leaves its name undefined until the member loads.
    let (stage_one, mut aliased, mut round) = match resumed.filter(|point| point.stage == 2) {
        Some(point) => (point.stage_one, point.aliased, Some((point.new, point.busy))),
        None => {
            for &id in stage_two {
                queue.reference(id)?;
            }
            (queue.order.len(), FxHashSet::default(), None)
        }
    };
    let mut first_round = true;
    loop {
        let (new, busy) = match round.take() {
            Some(flags) => flags,
            None => fallback_round(&mut queue, &mut aliased, (fallbacks, optional))?,
        };
        let point = first_round.then(|| Point { stage: 2, stage_one, aliased: aliased.clone(), new, busy });
        drain(&mut queue, point.as_ref())?;
        first_round = false;
        if !new && !busy {
            break;
        }
    }
    // Then, where lld-link would leave a name undefined (LLD #159669), follow
    // a chain of fallbacks to one that resolves, as link.exe does.
    loop {
        if !fallbacks {
            break;
        }
        let declared = sorted(&queue.declared);
        let target = |queue: &Queue<'_>, mut name: usize| {
            for _ in 0..=declared.len() {
                if queue.state.is_defined(name) || queue.provides(name) {
                    return true;
                }
                match declared.iter().find(|&&(_, from, _)| from == name) {
                    Some(&(_, _, to)) => name = to,
                    None => return false,
                }
            }
            false
        };
        let mut new = false;
        for &(_, from, to) in &declared {
            if queue.state.referenced_undefined(from) && !aliased.contains(&from) && target(&queue, to) {
                aliased.insert(from);
                queue.settle(from);
                queue.reference(to)?;
                new = true;
            }
        }
        if !new {
            break;
        }
        reference_optional(&mut queue, optional)?;
        drain(&mut queue, None)?;
    }
    let outcome =
        Outcome { order: queue.order, state: queue.state, missed: queue.missed, suspects: queue.suspects, stage_one };
    Ok((outcome, checkpoint))
}

/// One fallback round's settings: fallbacks are set before the queue runs
/// again, then the optional roots. Whether a fallback was new, and whether
/// tasks are queued.
fn fallback_round(
    queue: &mut Queue<'_>,
    aliased: &mut FxHashSet<usize>,
    (fallbacks, optional): (bool, &[usize]),
) -> Result<(bool, bool)> {
    let mut new = false;
    for (_, from, to) in sorted(&queue.declared) {
        if !fallbacks || !queue.state.referenced_undefined(from) || aliased.contains(&from) {
            continue;
        }
        // Only to a fallback defined, available from a library read or
        // itself aliased (lld-link's resolveAlternateNames); later rounds
        // try the others again.
        queue.grow(to);
        if !(queue.state.is_defined(to) || queue.provides(to) || aliased.contains(&to)) {
            continue;
        }
        aliased.insert(from);
        queue.settle(from);
        queue.reference(to)?;
        new = true;
    }
    reference_optional(queue, optional)?;
    Ok((new, !queue.tasks.is_empty()))
}

/// Fetch each of `optional` that is undefined and that a read library
/// provides; lld-link adds no reference for the others.
fn reference_optional(queue: &mut Queue<'_>, optional: &[usize]) -> Result<()> {
    for &id in optional {
        if !queue.state.is_defined(id) && queue.provider(id).is_some() {
            queue.reference(id)?;
        }
    }
    Ok(())
}

/// The `suspects` lld-link would report as duplicates (LLD #31950): the
/// member and a command-line object (`eager`) both define the name, not
/// both in COMDATs. link.exe, reading objects first, leaves the member out.
pub fn duplicates<'o, 'a: 'o>(
    suspects: impl Iterator<Item = (Member, usize)>,
    (objects, summaries): (&[ParsedCoff<'a>], &[Arc<ArchiveSymbols>]),
    member: impl Fn(Member) -> Option<&'o ParsedCoff<'a>>,
    names: &ArchiveNames<'_>,
) -> Vec<(Member, usize)> {
    suspects
        .filter(|&(loc, reason)| {
            let plain = |object: &ParsedCoff<'_>| plain_definition(object, reason, names);
            let Some(member) = member(loc).and_then(plain) else { return false };
            (objects.iter().zip(summaries))
                .filter(|(_, symbols)| symbols.defined.contains(&reason))
                .filter_map(|(object, _)| plain(object))
                .any(|object| object || member)
        })
        .collect()
}

/// Whether `object` defines `id` as an ordinary external (`Some(true)`), only
/// in a COMDAT (`Some(false)`), or not at all.
fn plain_definition(object: &ParsedCoff<'_>, id: usize, names: &ArchiveNames<'_>) -> Option<bool> {
    let mut found = None;
    let external = |symbol: &&bald_coff_types::Symbol| {
        symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number != 0
    };
    for symbol in object.symbols.iter().filter(external) {
        if names.lookup(object.symbol_name(symbol)) == Some(id) {
            let section = usize::try_from(symbol.section_number - 1).ok().and_then(|at| object.sections.get(at));
            let comdat = section.is_some_and(|s| s.characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0);
            found = Some(found.unwrap_or(false) || !comdat);
        }
    }
    found
}

/// A walk's member loads up to its [`Checkpoint`], as its caller kept them:
/// the objects, summaries and locations past `base` (the inputs before the
/// walk), the imports past theirs, the names claimed, the members loaded,
/// and each loaded member's queue entry; and how many libraries had their
/// requesters then. State a walk's loads change and that is not kept here
/// would differ in a resumed walk: `BALD_INTERNAL_TEST_PE_RESUME=0` walks
/// afresh, which tests compare against (`tests/pe/symbols.rs`).
pub struct Loaded<'a> {
    pub base: usize,
    pub objects: Vec<bald_pe_extract_types::ParsedCoff<'a>>,
    pub summaries: Vec<Arc<ArchiveSymbols>>,
    pub locs: Vec<Option<Member>>,
    pub import_base: usize,
    pub imports: Vec<bald_coff_archive::ShortImport>,
    pub import_ids: Vec<(usize, usize)>,
    pub claims: FxHashSet<usize>,
    pub members: FxHashSet<Member>,
    pub replay: Option<rustc_hash::FxHashMap<Member, Arc<Parsed>>>,
    pub requesters: usize,
}

/// The walk state its caller's loads change, as the caller holds it: the
/// objects, summaries and locations (past `base`, the inputs before the
/// walk), the imports and their name IDs (past `import_base`), the names
/// claimed and the members loaded; and how many libraries have their
/// requesters. [`Loaded::new`] keeps all of it and [`Loaded::restore`]
/// restores all of it, each naming every field: a field added here must be
/// handled in both, and a load that changes other state must add it here.
pub struct WalkView<'k, 'a> {
    pub base: usize,
    pub objects: &'k [bald_pe_extract_types::ParsedCoff<'a>],
    pub summaries: &'k [Arc<ArchiveSymbols>],
    pub locs: &'k [Option<Member>],
    pub import_base: usize,
    pub imports: &'k [bald_coff_archive::ShortImport],
    pub import_ids: &'k [(usize, usize)],
    pub claims: &'k FxHashSet<usize>,
    pub members: &'k FxHashSet<Member>,
    pub requesters: usize,
}

/// [`WalkView`]'s state to restore into, with the members' queue entries.
pub struct WalkMut<'k, 'a> {
    pub objects: &'k mut Vec<bald_pe_extract_types::ParsedCoff<'a>>,
    pub summaries: &'k mut Vec<Arc<ArchiveSymbols>>,
    pub locs: &'k mut Vec<Option<Member>>,
    pub imports: &'k mut Vec<bald_coff_archive::ShortImport>,
    pub import_ids: &'k mut Vec<(usize, usize)>,
    pub claims: &'k mut FxHashSet<usize>,
    pub members: &'k mut FxHashSet<Member>,
    pub replay: &'k mut rustc_hash::FxHashMap<Member, Arc<Parsed>>,
}

impl<'a> Loaded<'a> {
    /// The loads so far; the queue entries follow, once the caller has the
    /// latest one.
    pub fn new(view: WalkView<'_, 'a>) -> Self {
        let WalkView { base, objects, summaries, locs, import_base, imports, import_ids, claims, members, requesters } =
            view;
        Self {
            base,
            objects: objects[base..].to_vec(),
            summaries: summaries[base..].to_vec(),
            locs: locs[base..].to_vec(),
            import_base,
            imports: imports[import_base..].to_vec(),
            import_ids: import_ids[import_base..].to_vec(),
            claims: claims.clone(),
            members: members.clone(),
            replay: None,
            requesters,
        }
    }

    /// Restore these loads into `walk`, which holds the inputs before them;
    /// `walk`'s queue entries.
    fn restore<'k>(self, walk: WalkMut<'k, 'a>) -> &'k mut rustc_hash::FxHashMap<Member, Arc<Parsed>> {
        let Loaded {
            base: _,
            objects,
            summaries,
            locs,
            import_base: _,
            imports,
            import_ids,
            claims,
            members,
            replay,
            requesters: _,
        } = self;
        let WalkMut {
            objects: walk_objects,
            summaries: walk_summaries,
            locs: walk_locs,
            imports: walk_imports,
            import_ids: walk_import_ids,
            claims: walk_claims,
            members: walk_members,
            replay: walk_replay,
        } = walk;
        walk_objects.extend(objects);
        walk_summaries.extend(summaries);
        walk_locs.extend(locs);
        walk_imports.extend(imports);
        walk_import_ids.extend(import_ids);
        *walk_claims = claims;
        *walk_members = members;
        *walk_replay = replay.unwrap_or_default();
        walk_replay
    }
}

/// A round's checkpoint and its caller's loads, for the next round.
pub struct Resume<'a> {
    pub checkpoint: Checkpoint,
    pub loaded: Loaded<'a>,
}

impl<'a> Resume<'a> {
    /// Continue the next round from here, restoring these loads into
    /// `walk`, if it can: `walk` holds the same inputs as before them, the
    /// member stopped at is the last one loaded, every object loaded is the
    /// one still kept (`kept`: not after a reset), and no library added since
    /// (past this round's count of `requesters`) was requested by an input
    /// before that member. Returns the checkpoint, with that member's queue
    /// entry as this round makes it (`entry`), also put in `walk`'s.
    pub fn resume(
        self: Box<Self>,
        walk: WalkMut<'_, 'a>,
        requesters: &[(usize, String)],
        kept: impl Fn(Member) -> bool,
        entry: impl FnOnce(&bald_pe_extract_types::ParsedCoff<'a>, &Arc<ArchiveSymbols>) -> Parsed,
    ) -> Option<(Checkpoint, Arc<Parsed>)> {
        let Resume { checkpoint, loaded } = *self;
        let before = |by: &str| {
            let earlier = &loaded.objects[..loaded.objects.len().saturating_sub(1)];
            walk.objects.iter().chain(earlier).any(|object| object.name == by)
        };
        let added = requesters.get(loaded.requesters..)?;
        let usable = (walk.objects.len(), walk.imports.len()) == (loaded.base, loaded.import_base)
            && loaded.locs.last() == Some(&Some(checkpoint.member()))
            && loaded.locs.iter().flatten().all(|&loc| kept(loc))
            && added.iter().all(|(_, by)| !before(by));
        if !usable {
            return None;
        }
        let member = checkpoint.member();
        let (object, symbols) = (loaded.objects.last()?.clone(), loaded.summaries.last()?.clone());
        let replay = loaded.restore(walk);
        let entry = Arc::new(entry(&object, &symbols));
        replay.insert(member, entry.clone());
        Some((checkpoint, entry))
    }
}

/// Check a resumed walk against walking afresh: `walk` and `optional` as the
/// resumed walk took them, and its members' queue entries (`entries`). The
/// fresh walk loads only those entries, so it changes nothing; it must
/// select the same members in the same order, leave the same names missed
/// and suspect, and end in the same state. For test builds: a resumed walk
/// that differs means a checkpoint missed state its walk changed.
pub fn check_resumed<'s, 'i, 'n>(
    walk: Walk<'s>,
    optional: &[usize],
    lookups: (impl Fn(usize) -> Option<&'i LibraryIndex>, impl Fn(usize, usize) -> &'n [u8]),
    entries: &rustc_hash::FxHashMap<Member, Arc<Parsed>>,
    resumed: &Outcome,
) -> Result<()> {
    let load = |member: Member, _: &usize, _: &Frontier<'_>| {
        entries.get(&member).cloned().context("a fresh walk loads a member the resumed walk did not")
    };
    let (fresh, _) = walk_with_optional(walk, optional, lookups, load, None)?;
    let differs = [
        ("order", fresh.order != resumed.order),
        ("missed", fresh.missed != resumed.missed),
        ("suspects", fresh.suspects != resumed.suspects),
        ("stage one", fresh.stage_one != resumed.stage_one),
        ("state", !fresh.state.same(&resumed.state)),
    ];
    let differs: Vec<_> = differs.iter().filter(|(_, differs)| *differs).map(|(what, _)| *what).collect();
    anyhow::ensure!(differs.is_empty(), "a resumed selection walk differs from walking afresh: {}", differs.join(", "));
    Ok(())
}

/// The libraries read, by lowercase file name: a member that names another
/// in a `/DEFAULTLIB` has a later round add it, as lld-link mode walks.
pub struct ReadLibraries(FxHashSet<Vec<u8>>);

impl ReadLibraries {
    pub fn new<'p>(paths: impl Iterator<Item = &'p std::path::Path>) -> Self {
        Self(
            paths
                .filter_map(|path| path.file_name())
                .map(|name| name.as_encoded_bytes().to_ascii_lowercase())
                .collect(),
        )
    }

    /// Whether `object` names a library not read.
    pub fn named_by(&self, object: &ParsedCoff<'_>) -> bool {
        (object.directive_values(DirectiveOption::DefaultLib)).any(|name| !self.0.contains(&library_file_name(name)))
    }
}

/// A `/DEFAULTLIB` name as the file it names, lowercase: its last path
/// component, with `.lib` added where it has no extension.
fn library_file_name(name: &[u8]) -> Vec<u8> {
    let name = name.trim_ascii();
    let name = name.strip_prefix(b"\"").and_then(|name| name.strip_suffix(b"\"")).unwrap_or(name);
    let file = name.rsplit(|&byte| byte == b'/' || byte == b'\\').next().unwrap_or(name);
    let mut file = file.to_ascii_lowercase();
    if !file.contains(&b'.') {
        file.extend_from_slice(b".lib");
    }
    file
}
