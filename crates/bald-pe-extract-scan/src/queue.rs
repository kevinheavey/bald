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
use bald_pe_extract_types::{ArchiveSymbols, ParsedCoff};
use rustc_hash::FxHashSet;
use std::collections::VecDeque;
use std::sync::Arc;

type Member = (usize, u64);

/// No library read provides the name.
const NONE: u32 = u32::MAX;

/// A library's names, in its walk order, each with its member.
pub type LibraryIndex = Vec<(usize, Member)>;

/// `archive`'s names in lld-link's walk order (by name for a sorted second
/// linker member), each with its member at input `slot`.
pub fn library_index(
    archive: &bald_pe_extract_types::CachedArchive<'_>,
    slot: usize,
    i386: bool,
    lookup: impl Fn(&[u8]) -> Option<usize>,
) -> LibraryIndex {
    let mut index = archive.index.clone();
    if archive.sorted_index {
        index.sort_by(|a, b| a.0.cmp(b.0));
    }
    index.retain(|&(name, offset)| !imported_dll_main(archive, name, offset, i386));
    index.into_iter().filter_map(|(name, offset)| lookup(name).map(|id| (id, (slot, offset)))).collect()
}

/// Index, in parallel, every library in `archives` not yet in `indexes`.
pub fn index_libraries(
    archives: &rustc_hash::FxHashMap<usize, bald_pe_extract_types::CachedArchive<'_>>,
    indexes: &mut rustc_hash::FxHashMap<usize, LibraryIndex>,
    i386: bool,
    lookup: impl Fn(&[u8]) -> Option<usize> + Sync,
) {
    use rayon::prelude::*;
    let missing: Vec<usize> = archives.keys().copied().filter(|slot| !indexes.contains_key(slot)).collect();
    let built: Vec<_> =
        (missing.into_par_iter()).map(|slot| (slot, library_index(&archives[&slot], slot, i386, &lookup))).collect();
    indexes.extend(built);
}

/// Whether `name` at `offset` is `DllMain` (or its `__imp_` spelling) that an
/// import library provides. lld-link skips those, so a program's own
/// `DllMain` is never another DLL's: Xinput.lib exports one, and binding to it
/// crashed XInput1_4.dll on load (LLD #82050, #146610).
pub fn imported_dll_main(
    archive: &bald_pe_extract_types::CachedArchive<'_>,
    name: &[u8],
    offset: u64,
    i386: bool,
) -> bool {
    let name = name.strip_prefix(b"__imp_").unwrap_or(name);
    let name = if i386 { name.strip_prefix(b"_") } else { Some(name) };
    name == Some(b"DllMain") && matches!(archive.member(offset), Some(bald_coff_archive::Member::Import(_)))
}

/// An `/ALTERNATENAME` pair: a name and its fallback.
pub type Alternate = (usize, usize);

/// What a parsed object contributes: its symbols, the libraries its
/// directives queue and the fallbacks they declare.
#[derive(Clone)]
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
            Some((intern(&value[..equal]), intern(&value[equal + 1..])))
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
    /// first: an index into `members`, or `NONE`.
    lazy: Vec<u32>,
    members: Vec<Member>,
    /// Names a fetch is queued for, or that have a fallback: no fetch.
    settled: Vec<bool>,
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
            self.settled.resize(id + 1, false);
        }
    }

    /// A reference to `id`: fetch its provider if a read library has one.
    fn reference(&mut self, id: usize) -> Result<()> {
        if self.state.is_defined(id) {
            return Ok(());
        }
        self.state.reference(id)?;
        self.grow(id);
        if !self.settled[id] {
            if let Some(member) = self.provider(id) {
                self.settled[id] = true;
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
        self.lazy.get(id).filter(|&&at| at != NONE).map(|&at| self.members[at as usize])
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
}

/// Run the queue; `index` lists a library's names in its walk order with
/// each one's member, and `load` parses a member.
pub fn walk<'s, 'i>(
    walk: Walk<'s>,
    index: impl Fn(usize) -> &'i [(usize, Member)],
    load: impl FnMut(Member, &usize, &Frontier<'_>) -> Result<Arc<Parsed>>,
) -> Result<Outcome> {
    walk_with_optional(walk, &[], index, load)
}

/// [`walk`] with `/INCLUDEOPTIONAL` roots: like lld-link, each round fetches
/// those a read library provides after setting that round's fallbacks, so a
/// fallback's member loads first.
pub fn walk_with_optional<'s, 'i>(
    walk: Walk<'s>,
    optional: &[usize],
    index: impl Fn(usize) -> &'i [(usize, Member)],
    mut load: impl FnMut(Member, &usize, &Frontier<'_>) -> Result<Arc<Parsed>>,
) -> Result<Outcome> {
    let Walk { symbol_count, defined, command_line, deferred_libraries, stage_two, fallbacks, banned } = walk;
    let mut queue = Queue {
        tasks: VecDeque::new(),
        state: IdState::new(symbol_count)?,
        lazy: vec![NONE; symbol_count],
        members: Vec::new(),
        settled: vec![false; symbol_count],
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
                    for &(id, member) in index(slot) {
                        queue.grow(id);
                        if queue.state.is_defined(id) || queue.lazy[id] != NONE {
                            continue;
                        }
                        queue.lazy[id] = u32::try_from(queue.members.len())?;
                        queue.members.push(member);
                        if queue.state.referenced_undefined(id) && !queue.settled[id] {
                            queue.settled[id] = true;
                            queue.fetching.push(id);
                            queue.tasks.push_back(Task::Member(member, id));
                        }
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
    for &id in stage_two {
        queue.reference(id)?;
    }
    // Fallbacks are set before the queue runs again, each round; a queued
    // fetch still leaves its name undefined until the member loads.
    let mut aliased = FxHashSet::default();
    loop {
        let mut new = false;
        for (from, to) in queue.declared.clone() {
            if !fallbacks || !queue.state.referenced_undefined(from) || aliased.contains(&from) {
                continue;
            }
            // Only to a fallback defined, available from a library read or
            // itself aliased (lld-link's resolveAlternateNames); later rounds
            // try the others again.
            queue.grow(to);
            if !(queue.state.is_defined(to) || queue.lazy[to] != NONE || aliased.contains(&to)) {
                continue;
            }
            aliased.insert(from);
            queue.grow(from);
            queue.settled[from] = true;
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
        let declared = queue.declared.clone();
        let target = |queue: &Queue<'_>, mut name: usize| {
            for _ in 0..=declared.len() {
                if queue.state.is_defined(name) || queue.lazy.get(name).is_some_and(|&at| at != NONE) {
                    return true;
                }
                match declared.iter().find(|&&(from, _)| from == name) {
                    Some(&(_, to)) => name = to,
                    None => return false,
                }
            }
            false
        };
        let mut new = false;
        for &(from, to) in &declared {
            if queue.state.referenced_undefined(from) && !aliased.contains(&from) && target(&queue, to) {
                aliased.insert(from);
                queue.grow(from);
                queue.settled[from] = true;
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
    Ok(Outcome { order: queue.order, state: queue.state, missed: queue.missed, suspects: queue.suspects })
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
    names: &bald_pe_extract_types::names::ArchiveNames<'_>,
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
fn plain_definition(
    object: &ParsedCoff<'_>,
    id: usize,
    names: &bald_pe_extract_types::names::ArchiveNames<'_>,
) -> Option<bool> {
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
