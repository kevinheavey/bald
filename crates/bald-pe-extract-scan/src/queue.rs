//! lld-link's selection order, as its one task queue.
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
pub enum Step<'s> {
    /// An eager object.
    Object(&'s Parsed),
    /// An archive (or lazy object) slot.
    Library(usize),
}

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

/// Run the queue; `index` lists a library's names (if any) with each one's member,
/// `name` gives the name at a position of a library's archive index, and
/// `load` parses a member.
pub fn walk<'s, 'i, 'n>(
    walk: Walk<'s>,
    lookups: (impl Fn(usize) -> Option<&'i LibraryIndex>, impl Fn(usize, usize) -> &'n [u8]),
    load: impl FnMut(Member, &usize, &Frontier<'_>) -> Result<Arc<Parsed>>,
) -> Result<Outcome> {
    walk_with_optional(walk, &[], lookups, load)
}

/// [`walk`] with `/INCLUDEOPTIONAL` roots: like lld-link, each round fetches
/// those a read library provides after setting that round's fallbacks, so a
/// fallback's member loads first.
pub fn walk_with_optional<'s, 'i, 'n>(
    walk: Walk<'s>,
    optional: &[usize],
    (index, name): (impl Fn(usize) -> Option<&'i LibraryIndex>, impl Fn(usize, usize) -> &'n [u8]),
    mut load: impl FnMut(Member, &usize, &Frontier<'_>) -> Result<Arc<Parsed>>,
) -> Result<Outcome> {
    let Walk { symbol_count, defined, command_line, deferred_libraries, stage_two, fallbacks, banned } = walk;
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
    for step in command_line {
        queue.tasks.push_back(match step {
            Step::Object(parsed) => Task::Object(parsed),
            Step::Library(slot) => {
                queue.read.insert(slot);
                Task::Library(slot)
            }
        });
    }
    let mut drain = |queue: &mut Queue<'s>| -> Result<()> {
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
                    queue.parse(&parsed, false)?;
                    if !queue.state.is_defined(reason) {
                        queue.state.claim(reason);
                    }
                }
            }
        }
        Ok(())
    };
    drain(&mut queue)?;
    for &library in deferred_libraries {
        queue.queue_library(library);
    }
    drain(&mut queue)?;
    let stage_one = queue.order.len();
    for &id in stage_two {
        queue.reference(id)?;
    }
    // Fallbacks are set before the queue runs again, each round; a queued
    // fetch still leaves its name undefined until the member loads.
    let mut aliased = FxHashSet::default();
    loop {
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
        reference_optional(&mut queue, optional)?;
        let busy = !queue.tasks.is_empty();
        drain(&mut queue)?;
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
        drain(&mut queue)?;
    }
    Ok(Outcome { order: queue.order, state: queue.state, missed: queue.missed, suspects: queue.suspects, stage_one })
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
