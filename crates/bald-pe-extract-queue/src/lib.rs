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
use bald_coff_directive_option::DirectiveOption;
use bald_pe_extract_fresh::{
    Fresh,
    rounds::{Alternate, FallbackRound, Rounds},
};
use bald_pe_extract_types::{ArchiveSymbols, ParsedCoff};
use bald_pe_library_index::LibraryIndex;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::sync::Arc;

type Member = (usize, u64);

/// A name's word in `Selection::lazy`: its provider, packed, and whether it is
/// settled; one word, as a separate table and flag cost the walk much time.
const SETTLED: u64 = 1 << 63;
/// A provider kept in `Queue::spilled`, at the index in the low bits.
const SPILLED: u64 = 1 << 62;
/// No library read provides the name.
const NONE: u64 = SETTLED - 1;
/// Below `SPILLED`, a provider is its slot above its offset's bits.
const OFFSET_BITS: u32 = 43;

/// An object's symbols, the libraries it queues and fallbacks it declares.
#[derive(Clone, Default)]
pub struct Parsed {
    pub symbols: Arc<ArchiveSymbols>,
    pub libraries: Vec<usize>,
    pub alternates: Vec<Alternate>,
    pub anti_dependencies: Vec<usize>,
    /// Whether its directives name a library not loaded yet, which a later
    /// round may add.
    pub requests_unloaded: bool,
    /// The command line's `/DEFAULTLIB`s its `/NODEFAULTLIB`s name: read
    /// once the queue drains, they are not read at all if it loads first.
    /// One its own `/DEFAULTLIB` names is read with its other libraries.
    pub suppresses: Vec<usize>,
}

/// What each library loaded whole imports, given `(slot, name)` pairs.
pub fn whole_imports(names: &[(usize, usize)]) -> Vec<(usize, Parsed)> {
    let mut slots = std::collections::BTreeMap::<usize, ArchiveSymbols>::new();
    for &(slot, id) in names {
        slots.entry(slot).or_default().defined.push(id);
    }
    let parsed = |symbols| Parsed { symbols: Arc::new(symbols), ..Default::default() };
    slots.into_iter().map(|(slot, symbols)| (slot, parsed(symbols))).collect()
}

/// The `/ALTERNATENAME` pairs `object` declares, by symbol ID; `intern`
/// gives a name its ID, even one nothing else names (a chain's middle).
pub fn alternates(
    object: &ParsedCoff<'_>,
    symbols: &ArchiveSymbols,
    mut intern: impl FnMut(&[u8]) -> usize,
) -> Vec<Alternate> {
    if !symbols.alternate_names {
        return Vec::new();
    }
    (object.directive_values(DirectiveOption::AlternateName))
        .filter_map(|value| {
            let equal = value.iter().position(|&byte| byte == b'=')?;
            Some((Arc::from(&value[..equal]), intern(&value[..equal]), intern(&value[equal + 1..])))
        })
        .collect()
}

/// The weak names a parse defines: none where they are not known yet.
fn weak_ids(symbols: &ArchiveSymbols) -> &[usize] {
    symbols.weak_ids.get().map_or(&[], Vec::as_slice)
}

/// One command-line input, in command-line order.
#[derive(Clone, Copy)]
pub enum Step<'s> {
    /// An eager object.
    Object(&'s Parsed),
    /// The names a library loaded whole imports. Unlike an object's, they do
    /// not clash with a member fetched before: lld-link replaces them.
    Imports(&'s Parsed),
    /// An archive (or lazy object) slot.
    Library(usize),
    /// A member loaded before LTO's code generation, which stays loaded. The
    /// walk's `defined` holds its names.
    Loaded(Member, &'s Parsed),
}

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
    pub banned: &'s FxHashSet<(Member, usize)>,
    /// What members loaded after the late roots export: referenced when the
    /// queue next drains, before that round's fallbacks.
    pub late_exports: &'s FxHashMap<Member, Vec<usize>>,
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

enum Task<'s> {
    Object(&'s Parsed, Option<Fresh>),
    Imports(&'s Parsed),
    Library(usize),
    Member(Member, usize),
    Loaded(Member, &'s Parsed),
}

struct Queue<'s> {
    tasks: VecDeque<Task<'s>>,
    selection: Selection,
}

/// Everything a checkpoint can copy directly. Pending tasks need separate
/// handling because command-line objects borrow the current walk's inputs.
#[derive(Clone)]
struct Selection {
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
    /// See [`Outcome::optional`].
    optional: FxHashSet<usize>,
    /// The late exports to reference in the next round.
    exports: Vec<usize>,
    /// The first `/ALTERNATENAME` of each name in `declares`.
    declared: Vec<Alternate>,
    declares: FxHashSet<usize>,
    anti_dependencies: FxHashSet<usize>,
    /// In an ARM64EC link, the ARM64EC spelling a read library offers of each
    /// plain function name.
    ec_functions: FxHashMap<usize, usize>,
}

impl Selection {
    /// `self.clone()`, whose tables of every name take every worker: their
    /// pages are new, and a large link has millions of names.
    fn copy(&self, par: &bald_par::Par, names: usize) -> Self {
        let Self { state, lazy, by_command_line, .. } = self;
        let small = Self {
            state: IdState::default(),
            lazy: Vec::new(),
            by_command_line: Vec::new(),
            spilled: self.spilled.clone(),
            read: self.read.clone(),
            pulled: self.pulled.clone(),
            order: self.order.clone(),
            fetching: self.fetching.clone(),
            fetched: self.fetched,
            missed: self.missed.clone(),
            suspects: self.suspects.clone(),
            optional: self.optional.clone(),
            exports: self.exports.clone(),
            declared: self.declared.clone(),
            declares: self.declares.clone(),
            anti_dependencies: self.anti_dependencies.clone(),
            ec_functions: self.ec_functions.clone(),
        };
        // Copied to where they have room for `names`, and settled for those.
        let mut settled = Vec::with_capacity(names.max(lazy.len()));
        par.extend(&mut settled, par.iter(lazy).with_min_len(1 << 14).copied());
        bald_parallel_write::grow_to(par, &mut settled, names, NONE);
        let mut listed = Vec::with_capacity(names.max(by_command_line.len()));
        par.extend(&mut listed, par.iter(by_command_line).with_min_len(1 << 16).copied());
        bald_parallel_write::grow_to(par, &mut listed, names, false);
        Self { state: state.copy(par), lazy: settled, by_command_line: listed, ..small }
    }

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

    /// In an ARM64EC link, whether a library at `slot` may not offer a
    /// function whose other spelling is `pair` (lld-link's `checkLazyECPair`):
    /// something defines that spelling, another library offers it, or this
    /// one's member for it is being fetched.
    #[cold]
    fn pair_taken(&self, pair: usize, slot: usize) -> bool {
        pair != usize::MAX
            && (self.state.is_defined(pair)
                || self.provider(pair).is_some_and(|(library, _)| library != slot || self.settled(pair)))
    }

    /// Start a fallback round, and return whether the last one's fallbacks
    /// alone matter to it. An ARM64EC name's reference is also another's.
    fn begin(&self, rounds: &mut Rounds) -> bool {
        rounds.begin(self.exports.is_empty() && self.ec_functions.is_empty(), &self.declared)
    }

    fn alternate_target(&self, id: usize) -> bool {
        (self.state.is_defined(id) || self.provides(id)) && !self.anti_dependencies.contains(&id)
    }
}

impl Queue<'_> {
    /// Read `libraries`, whose turns follow each other, by every worker, if
    /// they are large and none has an ARM64EC function. Until the last one is
    /// read, only these change what is provided, and the fetches wait.
    fn read_libraries<'n>(
        &mut self,
        par: &bald_par::Par,
        libraries: &[(usize, &LibraryIndex)],
        name: &impl Fn(usize, usize) -> &'n [u8],
    ) -> bool {
        let selection = &mut self.selection;
        let lists: Vec<&[(usize, Member)]> = libraries.iter().map(|(_, library)| &library.entries[..]).collect();
        if libraries.iter().any(|(slot, library)| !library.pairs.is_empty() || *slot as u64 >= SPILLED >> OFFSET_BITS) {
            return false;
        }
        let known = selection.lazy.len();
        let fits = |&(id, (_, offset)): &(usize, Member)| id < known && offset < 1 << OFFSET_BITS;
        if lists.iter().map(|list| list.len()).sum::<usize>() < 1 << 17
            || !par.iter(&lists).all(|list| list.iter().all(fits))
        {
            return false;
        }
        let open = |id| !selection.state.is_defined(id) && !selection.provides(id);
        let Some(first) = bald_pe_extract_fresh::first_entries(par, &lists, known, open) else { return false };
        let starts: Vec<usize> =
            (lists.iter()).scan(0, |end, list| Some(std::mem::replace(end, *end + list.len()))).collect();
        let state = &selection.state;
        // Each fetch's library, its entry there, and the name's ID.
        let mut fetches: Vec<(usize, usize, usize)> = (par.iter_mut(&mut selection.lazy).zip(first).enumerate())
            .filter(|(_, (_, first))| *first != u32::MAX)
            .filter_map(|(id, (word, first))| {
                let library = starts.partition_point(|&start| start <= first as usize) - 1;
                let at = first as usize - starts[library];
                let (slot, offset) = lists[library][at].1;
                let settled = *word & SETTLED;
                let fetched = settled == 0 && state.referenced_undefined(id);
                *word = settled | ((slot as u64) << OFFSET_BITS) | offset | if fetched { SETTLED } else { 0 };
                fetched.then_some((library, at, id))
            })
            .collect();
        fetches.sort_unstable();
        for fetches in fetches.chunk_by_mut(|a, b| a.0 == b.0) {
            let (slot, library) = libraries[fetches[0].0];
            if !library.positions.is_empty() {
                let name = |at: usize| name(slot, library.positions[at]);
                fetches.sort_by(|a, b| name(a.1).cmp(name(b.1)));
            }
            for &(_, at, id) in &*fetches {
                selection.fetching.push(id);
                self.tasks.push_back(Task::Member(library.entries[at].1, id));
            }
        }
        true
    }

    /// A reference to `id`: fetch its provider if a read library has one.
    fn reference(&mut self, id: usize) -> Result<()> {
        let selection = &mut self.selection;
        if selection.state.is_defined(id) {
            return Ok(());
        }
        selection.state.reference(id)?;
        selection.grow(id);
        if !selection.settled(id) {
            if let Some(member) = selection.provider(id) {
                selection.lazy[id] |= SETTLED;
                selection.fetching.push(id);
                self.tasks.push_back(Task::Member(member, id));
            } else if let Some(&function) = selection.ec_functions.get(&id) {
                // In an ARM64EC link, x64 code calling `f` reaches `#f`.
                return self.reference(function);
            } else {
                selection.missed.push(id);
            }
        }
        Ok(())
    }

    /// Define and reference what `parsed` does: of its symbols only those in
    /// `fresh`, if given, as the others would change nothing.
    fn parse<const COMMAND_LINE: bool>(&mut self, parsed: &Parsed, fresh: Option<&Fresh>) -> Result<()> {
        let selection = &mut self.selection;
        let symbols = &parsed.symbols;
        let weak = weak_ids(symbols);
        selection
            .anti_dependencies
            .extend(parsed.anti_dependencies.iter().copied().filter(|&id| !selection.state.is_defined(id)));
        if !selection.anti_dependencies.is_empty() {
            for id in &symbols.defined {
                selection.anti_dependencies.remove(id);
            }
            for id in weak.iter().filter(|id| !parsed.anti_dependencies.contains(id)) {
                selection.anti_dependencies.remove(id);
            }
        }
        let mut define = |id: usize| {
            if COMMAND_LINE {
                if id >= selection.by_command_line.len() {
                    selection.by_command_line.resize(id + 1, false);
                }
                selection.by_command_line[id] = true;
            }
            selection.state.add_definitions([id])
        };
        match fresh {
            Some(fresh) => fresh.defined.iter().try_for_each(|&id| define(id as usize))?,
            None => symbols.defined.iter().try_for_each(|&id| define(id))?,
        }
        selection.state.add_definitions(weak.iter().copied())?;
        match fresh {
            Some(fresh) => fresh.undefined.iter().try_for_each(|&id| self.reference(id as usize))?,
            None => symbols.undefined.iter().try_for_each(|&id| self.reference(id))?,
        }
        for &library in &parsed.libraries {
            self.queue_library(library);
        }
        self.selection.read.extend(parsed.suppresses.iter().copied());
        // Many objects repeat the same few names' pairs, the first of each
        // counting.
        let Selection { declared, declares, .. } = &mut self.selection;
        declared.extend(parsed.alternates.iter().filter(|&&(_, from, _)| declares.insert(from)).cloned());
        Ok(())
    }

    fn queue_library(&mut self, library: usize) {
        if self.selection.read.insert(library) {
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
    Object(Arc<ArchiveSymbols>, Vec<usize>, Vec<Alternate>, Vec<usize>),
    Library(usize),
    Loaded(Member),
}

impl PartialEq for StepInput {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (
                Self::Object(a, libraries, alternates, anti),
                Self::Object(b, other_libraries, other_alternates, other_anti),
            ) => {
                // A round may rebuild a summary (the command line's, without
                // the delay-load helper), so compare what the walk reads.
                (Arc::ptr_eq(a, b)
                    || a.defined == b.defined && a.undefined == b.undefined && weak_ids(a) == weak_ids(b))
                    && libraries == other_libraries
                    && alternates == other_alternates
                    && anti == other_anti
            }
            (Self::Library(a), Self::Library(b)) => a == b,
            (Self::Loaded(a), Self::Loaded(b)) => a == b,
            _ => false,
        }
    }
}

impl Inputs {
    fn of((defined, command_line, deferred, banned): FirstInputs<'_, '_>, late: (&[usize], &[usize], bool)) -> Self {
        let command_line = (command_line.iter())
            .map(|step| match step {
                Step::Object(parsed) | Step::Imports(parsed) => StepInput::Object(
                    parsed.symbols.clone(),
                    parsed.libraries.clone(),
                    parsed.alternates.clone(),
                    parsed.anti_dependencies.clone(),
                ),
                Step::Library(slot) => StepInput::Library(*slot),
                Step::Loaded(member, _) => StepInput::Loaded(*member),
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
            && (!matches!(point, Point::Fallback { .. }) || self.late == saved.late)
    }
}

impl Queue<'_> {
    /// The queue now, for `member`'s parse to resume from; none while a
    /// command-line object waits, which the checkpoint cannot hold.
    fn checkpoint(
        &self,
        par: &bald_par::Par,
        inputs: &Inputs,
        point: &Point,
        member: (Member, usize),
    ) -> Option<Checkpoint> {
        let Queue { tasks: queued, selection } = self;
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
    fn restore(&mut self, saved: Checkpoint) -> (Point, usize) {
        let Checkpoint { inputs: _, point, member: (_, reason), tasks, libraries, selection } = saved;
        let Queue { tasks: queued, selection: current } = self;
        let names = current.lazy.len();
        let command_line_names = current.by_command_line.len();
        *current = selection;
        current.lazy.resize(names.max(current.lazy.len()), NONE);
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
pub fn walk_with_optional<'s, 'i, 'n, L: Into<Loaded>>(
    par: &bald_par::Par,
    walk: Walk<'s>,
    optional: &[usize],
    (index, name): (impl Fn(usize) -> Option<&'i LibraryIndex>, impl Fn(usize, usize) -> &'n [u8]),
    mut load: impl FnMut(Member, &usize, &Frontier<'_>) -> Result<L>,
    resume: Option<(Checkpoint, Arc<Parsed>)>,
    stage: Option<&mut Option<Stage>>,
) -> Result<(Outcome, Option<Checkpoint>)> {
    let Walk { symbol_count, defined, command_line, deferred_libraries, stage_two, fallbacks, banned, late_exports } =
        walk;
    let inputs = Inputs::of((&defined, &command_line, deferred_libraries, banned), (stage_two, optional, fallbacks));
    let resume = resume.filter(|(saved, _)| inputs.reach(&saved.inputs, &saved.point));
    let mut queue = Queue {
        tasks: VecDeque::new(),
        selection: Selection {
            state: IdState::new(symbol_count)?,
            lazy: par.into_iter(0..symbol_count).map(|_| NONE).collect(),
            spilled: Vec::new(),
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
            && inputs.reach(&kept.inputs, &Point::Deferred)
            && !kept.selection.order.iter().any(|member| late_exports.contains_key(member))
    });
    let continued = from.is_some();
    if let Some(kept) = from {
        queue.selection = kept.selection.copy(par, queue.selection.lazy.len());
    } else {
        queue.selection.state.add_definitions(defined)?;
    }
    let (mut checkpoint, mut tried) = (None, false);
    // `point`: where a drain that may keep a checkpoint runs.
    let mut drain = |queue: &mut Queue<'s>, point: Option<&Point>| -> Result<()> {
        // Libraries left of a run that is read one by one.
        let mut single = 0usize;
        while let Some(task) = queue.tasks.pop_front() {
            if single > 0 {
                single -= 1;
            } else if let Task::Library(slot) = task
                && matches!(queue.tasks.front(), Some(Task::Library(_)))
            {
                let run = queue.tasks.iter().map_while(|task| match task {
                    Task::Library(slot) => Some(*slot),
                    Task::Object(..) | Task::Imports(_) | Task::Member(..) | Task::Loaded(..) => None,
                });
                let slots: Vec<usize> = std::iter::once(slot).chain(run).collect();
                let libraries: Vec<_> = slots.iter().filter_map(|&slot| Some((slot, index(slot)?))).collect();
                if queue.read_libraries(par, &libraries, &name) {
                    queue.tasks.drain(..slots.len() - 1);
                    continue;
                }
                single = slots.len() - 1;
            }
            match task {
                Task::Object(parsed, fresh) => queue.parse::<true>(parsed, fresh.as_ref())?,
                Task::Imports(parsed) => queue.parse::<false>(parsed, None)?,
                Task::Loaded(member, parsed) => {
                    queue.selection.order.push(member);
                    queue.parse::<false>(parsed, None)?;
                }
                Task::Library(slot) => {
                    let selection = &mut queue.selection;
                    // Which names a library provides and fetches does not
                    // depend on its walk order (a repeated name keeps its
                    // first entry either way); the fetches' order does.
                    let Some(library) = index(slot) else { continue };
                    let mut fetches = Vec::new();
                    for (at, &(id, member)) in library.entries.iter().enumerate() {
                        selection.grow(id);
                        if selection.state.is_defined(id) || selection.provides(id) {
                            continue;
                        }
                        let pair = library.pairs.get(at).copied();
                        if let Some((pair, _)) = pair
                            && selection.pair_taken(pair, slot)
                        {
                            continue;
                        }
                        selection.provide(id, member);
                        // An ARM64EC function's plain name referenced fetches it.
                        let plain = pair.filter(|&(plain, ec)| ec && plain != usize::MAX).map(|(plain, _)| plain);
                        if let Some(plain) = plain {
                            selection.ec_functions.insert(plain, id);
                        }
                        let plain_referenced = plain.is_some_and(|plain| {
                            selection.state.referenced_undefined(plain) && !selection.provides(plain)
                        });
                        if (selection.state.referenced_undefined(id) || plain_referenced) && !selection.settled(id) {
                            selection.lazy[id] |= SETTLED;
                            fetches.push((at, id, member));
                        }
                    }
                    if !library.positions.is_empty() {
                        let name = |at: usize| name(slot, library.positions[at]);
                        fetches.sort_by(|a, b| name(a.0).cmp(name(b.0)));
                    }
                    for (_, id, member) in fetches {
                        selection.fetching.push(id);
                        queue.tasks.push_back(Task::Member(member, id));
                    }
                }
                Task::Member(member, reason) => {
                    let selection = &mut queue.selection;
                    selection.fetched += 1;
                    if banned.contains(&(member, reason)) {
                        continue;
                    }
                    if !selection.pulled.insert(member) {
                        if !selection.state.is_defined(reason) {
                            selection.state.claim(reason);
                        }
                        continue;
                    }
                    selection.order.push(member);
                    if selection.state.is_defined(reason) && selection.by_command_line.get(reason).is_some_and(|&b| b) {
                        selection.suspects.push((member, reason));
                    }
                    let frontier = selection.state.frontier(&selection.fetching[selection.fetched..], 0);
                    let Loaded { parsed, fresh } = load(member, &reason, &frontier)?.into();
                    // Only the first such member: its caller keeps its loads there.
                    if parsed.requests_unloaded && !std::mem::replace(&mut tried, true) {
                        checkpoint = point.and_then(|point| queue.checkpoint(par, &inputs, point, (member, reason)));
                    }
                    queue.parse::<false>(&parsed, fresh.as_ref())?;
                    queue.selection.exports.extend(late_exports.get(&member).into_iter().flatten());
                    if !queue.selection.state.is_defined(reason) {
                        queue.selection.state.claim(reason);
                    }
                }
            }
        }
        Ok(())
    };
    let resumed = match resume {
        Some((saved, parsed)) => {
            let (point, reason) = queue.restore(saved);
            queue.parse::<false>(&parsed, None)?;
            if !queue.selection.state.is_defined(reason) {
                queue.selection.state.claim(reason);
            }
            Some(point)
        }
        None if continued => None,
        None => {
            let objects: Vec<&ArchiveSymbols> = (command_line.iter())
                .filter_map(|step| match step {
                    Step::Object(parsed) => Some(&*parsed.symbols),
                    Step::Imports(_) | Step::Library(_) | Step::Loaded(..) => None,
                })
                .collect();
            let mut fresh = Fresh::of_command_line(par, &objects, symbol_count).into_iter();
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
            None
        }
    };
    if !continued && matches!(resumed, None | Some(Point::Initial)) {
        drain(&mut queue, Some(&Point::Initial))?;
        for &library in deferred_libraries {
            queue.queue_library(library);
        }
    }
    if !continued && !matches!(resumed, Some(Point::Fallback { .. })) {
        drain(&mut queue, Some(&Point::Deferred))?;
        if let Some(stage) = stage {
            *stage = Some(Stage { inputs: inputs.clone(), selection: queue.selection.copy(par, 0) });
        }
    }
    // Fallbacks are set before the queue runs again, each round.
    let (stage_one, mut aliased, mut round) = match resumed {
        Some(Point::Fallback { stage_one, aliased, round }) => (stage_one, aliased, Some(round)),
        _ => {
            for &id in stage_two {
                queue.reference(id)?;
            }
            (queue.selection.order.len(), FxHashSet::default(), None)
        }
    };
    let mut first_round = true;
    let mut rounds = Rounds::default();
    loop {
        let progress = match round.take() {
            Some(flags) => flags,
            None => fallback_round(&mut queue, &mut aliased, (fallbacks, optional), &mut rounds)?,
        };
        let point = first_round.then(|| Point::Fallback { stage_one, aliased: aliased.clone(), round: progress });
        drain(&mut queue, point.as_ref())?;
        first_round = false;
        if progress.settled() {
            break;
        }
    }
    // Then, where lld-link would leave a name undefined (LLD #159669), follow
    // a chain of fallbacks to one that resolves, as link.exe does.
    let mut rounds = Rounds::default();
    let (mut fallback, mut resolves) = (FxHashMap::default(), FxHashMap::default());
    loop {
        if !fallbacks {
            break;
        }
        if !queue.selection.begin(&mut rounds) {
            fallback = rounds.declared.iter().rev().map(|&(_, from, to)| (from, to)).collect();
            // Whether each name followed leads to one that resolves.
            resolves.clear();
        }
        let mut target = |queue: &Queue<'_>, name: usize| {
            bald_pe_names::chains::end(&mut resolves, name, false, |name| {
                if queue.selection.alternate_target(name) {
                    return Err(true);
                }
                fallback.get(&name).copied().ok_or(false)
            })
        };
        let new = rounds.next(|from, to| {
            let set =
                queue.selection.state.referenced_undefined(from) && !aliased.contains(&from) && target(&queue, to);
            if set {
                aliased.insert(from);
                queue.selection.settle(from);
                queue.reference(to)?;
            }
            Ok(set)
        })?;
        if !new && queue.selection.exports.is_empty() {
            break;
        }
        reference_exports(&mut queue)?;
        reference_optional(&mut queue, optional)?;
        rounds.quiet = queue.tasks.is_empty();
        drain(&mut queue, None)?;
    }
    let Selection { order, state, mut missed, suspects, optional, .. } = queue.selection;
    // A name is missed once for each time something asks for it.
    par.sort_unstable(&mut missed);
    missed.dedup();
    Ok((Outcome { order, state, missed, suspects, optional, stage_one }, checkpoint))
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
        queue.selection.grow(to);
        if !(queue.selection.alternate_target(to) || aliased.contains(&to)) {
            return Ok(false);
        }
        aliased.insert(from);
        queue.selection.settle(from);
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
        if !queue.selection.state.is_defined(id) && queue.selection.provider(id).is_some() {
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
