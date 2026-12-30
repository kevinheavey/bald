//! The queue in which lld-link reads files and libraries, and what taking one
//! task does. `bald-pe-extract-queue` runs it.
use anyhow::Result;
use bald_archive_extract::IdState;
use bald_pe_extract_fresh::{
    Fresh,
    rounds::{Alternate, Rounds},
};
use bald_pe_extract_level::providers::{Member, Providers};
use bald_pe_extract_steps::{Parsed, weak_ids};
use bald_pe_library_index::LibraryIndex;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;

/// Fetches not to make: members, each with the name it would be loaded for.
pub type Banned = FxHashSet<(Member, usize)>;

pub enum Task<'s> {
    Object(&'s Parsed, Option<Fresh>),
    Imports(&'s Parsed),
    Library(usize),
    Member(Member, usize),
    Loaded(Member, &'s Parsed),
}

pub struct Queue<'s> {
    pub tasks: VecDeque<Task<'s>>,
    pub selection: Selection,
    /// How many tasks to take before trying a run of members together, and
    /// how many to when that next loads few.
    pub single: usize,
    pub patience: usize,
}

/// Everything a checkpoint can copy directly. Pending tasks need separate
/// handling because command-line objects borrow the current walk's inputs.
#[derive(Clone)]
pub struct Selection {
    pub state: IdState,
    /// What a library read provides of each name, and those settled.
    pub lazy: Providers,
    pub read: FxHashSet<usize>,
    pub pulled: FxHashSet<Member>,
    pub order: Vec<Member>,
    /// The names of queued member fetches, oldest at `fetched`, for
    /// speculative parsing ahead of the queue.
    pub fetching: Vec<usize>,
    pub fetched: usize,
    /// Names referenced while no library read provided them.
    pub missed: Vec<usize>,
    /// Names a command-line object defines.
    pub by_command_line: Vec<bool>,
    /// Members loaded for a name a command-line object defined meanwhile.
    pub suspects: Vec<(Member, usize)>,
    /// The `/INCLUDEOPTIONAL` names that were fetched.
    pub optional: FxHashSet<usize>,
    /// The late exports to reference in the next round.
    pub exports: Vec<usize>,
    /// The first `/ALTERNATENAME` of each name in `declares`.
    pub declared: Vec<Alternate>,
    pub declares: FxHashSet<usize>,
    pub anti_dependencies: FxHashSet<usize>,
    /// In an ARM64EC link, the ARM64EC spelling a read library offers of each
    /// plain function name.
    pub ec_functions: FxHashMap<usize, usize>,
}

impl Selection {
    /// `self.clone()`, whose tables of every name take every worker: their
    /// pages are new, and a large link has millions of names.
    pub fn copy(&self, par: &bald_par::Par, names: usize) -> Self {
        let Self { state, lazy, by_command_line, .. } = self;
        let small = Self {
            state: IdState::default(),
            lazy: Providers::default(),
            by_command_line: Vec::new(),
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
        let mut listed = Vec::with_capacity(names.max(by_command_line.len()));
        par.extend(&mut listed, par.iter(by_command_line).with_min_len(1 << 16).copied());
        bald_parallel_write::grow_to(par, &mut listed, names, false);
        Self { state: state.copy(par), lazy: lazy.copy(par, names), by_command_line: listed, ..small }
    }

    /// In an ARM64EC link, whether a library at `slot` may not offer a
    /// function whose other spelling is `pair` (lld-link's `checkLazyECPair`):
    /// something defines that spelling, another library offers it, or this
    /// one's member for it is being fetched.
    #[cold]
    pub fn pair_taken(&self, pair: usize, slot: usize) -> bool {
        pair != usize::MAX
            && (self.state.is_defined(pair)
                || self.lazy.provider(pair).is_some_and(|(library, _)| library != slot || self.lazy.settled(pair)))
    }

    /// Start a fallback round, and return whether the last one's fallbacks
    /// alone matter to it. An ARM64EC name's reference is also another's.
    pub fn begin(&self, rounds: &mut Rounds) -> bool {
        rounds.begin(self.exports.is_empty() && self.ec_functions.is_empty(), &self.declared)
    }

    pub fn alternate_target(&self, id: usize) -> bool {
        (self.state.is_defined(id) || self.lazy.provides(id)) && !self.anti_dependencies.contains(&id)
    }

    /// `parsed` has weak externals that only stand in until a definition
    /// comes. `weak` are its other weak names too.
    pub fn note_anti_dependencies(&mut self, parsed: &Parsed, weak: &[usize]) {
        self.anti_dependencies
            .extend(parsed.anti_dependencies.iter().copied().filter(|&id| !self.state.is_defined(id)));
        if !self.anti_dependencies.is_empty() {
            for id in &parsed.symbols.defined {
                self.anti_dependencies.remove(id);
            }
            for id in weak.iter().filter(|id| !parsed.anti_dependencies.contains(id)) {
                self.anti_dependencies.remove(id);
            }
        }
    }

    pub fn define<const COMMAND_LINE: bool>(&mut self, ids: impl Iterator<Item = usize>) -> Result<()> {
        for id in ids {
            if COMMAND_LINE {
                if id >= self.by_command_line.len() {
                    self.by_command_line.resize(id + 1, false);
                }
                self.by_command_line[id] = true;
            }
            self.state.add_definitions([id])?;
        }
        Ok(())
    }

    /// The names that a library provides now and that were asked for, each
    /// with its entry there and its member.
    pub fn offer(&mut self, slot: usize, library: &LibraryIndex) -> Vec<(usize, usize, Member)> {
        let mut fetches = Vec::new();
        for (at, &(id, member)) in library.entries.iter().enumerate() {
            self.lazy.grow_to(id + 1);
            if self.state.is_defined(id) || self.lazy.provides(id) {
                continue;
            }
            let pair = library.pairs.get(at).copied();
            if let Some((pair, _)) = pair
                && self.pair_taken(pair, slot)
            {
                continue;
            }
            self.lazy.provide(id, member);
            // An ARM64EC function's plain name referenced fetches it.
            let plain = pair.filter(|&(plain, ec)| ec && plain != usize::MAX).map(|(plain, _)| plain);
            if let Some(plain) = plain {
                self.ec_functions.insert(plain, id);
            }
            let plain_referenced =
                plain.is_some_and(|plain| self.state.referenced_undefined(plain) && !self.lazy.provides(plain));
            if (self.state.referenced_undefined(id) || plain_referenced) && !self.lazy.settled(id) {
                self.lazy.settle(id);
                fetches.push((at, id, member));
            }
        }
        fetches
    }

    /// Whether the member fetched for the name `reason` has to be loaded.
    pub fn begin_member(&mut self, member: Member, reason: usize, banned: &Banned) -> bool {
        self.fetched += 1;
        if banned.contains(&(member, reason)) {
            return false;
        }
        if !self.pulled.insert(member) {
            if !self.state.is_defined(reason) {
                self.state.claim(reason);
            }
            return false;
        }
        self.order.push(member);
        if self.state.is_defined(reason) && self.by_command_line.get(reason).is_some_and(|&b| b) {
            self.suspects.push((member, reason));
        }
        true
    }

    /// Many objects repeat the same few names' pairs, the first of each
    /// counting.
    pub fn declare(&mut self, alternates: &[Alternate]) {
        for alternate in alternates {
            if self.declares.insert(alternate.1) {
                self.declared.push(alternate.clone());
            }
        }
    }
}

impl Queue<'_> {
    /// Offer the names of a library, and fetch those that were asked for.
    pub fn read_library<'n>(&mut self, slot: usize, library: &LibraryIndex, name: &impl Fn(usize, usize) -> &'n [u8]) {
        let fetches = self.selection.offer(slot, library);
        self.fetch_all(slot, library, fetches, name);
    }

    /// Queue the `fetches` from a library, each its entry there, its name and its member.
    pub fn fetch_all<'n>(
        &mut self,
        slot: usize,
        library: &LibraryIndex,
        mut fetches: Vec<(usize, usize, Member)>,
        name: &impl Fn(usize, usize) -> &'n [u8],
    ) {
        // Which names a library provides and fetches does not depend on its
        // walk order (a repeated name keeps its first entry either way); the
        // fetches' order does.
        if !library.positions.is_empty() {
            let name = |at: usize| name(slot, library.positions[at]);
            fetches.sort_by(|a, b| name(a.0).cmp(name(b.0)));
        }
        for (_, id, member) in fetches {
            self.fetch(id, member);
        }
    }

    /// What is left to do when `parsed`, loaded for the name `reason`, was read.
    pub fn finish_member(&mut self, parsed: &Parsed, fresh: Option<&Fresh>, reason: usize) -> Result<()> {
        self.parse::<false>(parsed, fresh)?;
        if !self.selection.state.is_defined(reason) {
            self.selection.state.claim(reason);
        }
        Ok(())
    }

    pub fn fetch(&mut self, id: usize, member: Member) {
        self.selection.fetching.push(id);
        self.tasks.push_back(Task::Member(member, id));
    }

    /// A reference to `id`: fetch its provider if a read library has one.
    pub fn reference(&mut self, id: usize) -> Result<()> {
        let selection = &mut self.selection;
        if selection.state.is_defined(id) {
            return Ok(());
        }
        selection.state.reference(id)?;
        selection.lazy.grow_to(id + 1);
        if !selection.lazy.settled(id) {
            if let Some(member) = selection.lazy.provider(id) {
                selection.lazy.settle(id);
                self.fetch(id, member);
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
    pub fn parse<const COMMAND_LINE: bool>(&mut self, parsed: &Parsed, fresh: Option<&Fresh>) -> Result<()> {
        let symbols = &parsed.symbols;
        let weak = weak_ids(symbols);
        self.selection.note_anti_dependencies(parsed, weak);
        match fresh {
            Some(fresh) => self.selection.define::<COMMAND_LINE>(fresh.defined.iter().map(|&id| id as usize))?,
            None => self.selection.define::<COMMAND_LINE>(symbols.defined.iter().copied())?,
        }
        self.selection.state.add_definitions(weak.iter().copied())?;
        match fresh {
            Some(fresh) => self.references(fresh.undefined.iter().map(|&id| id as usize))?,
            None => self.references(symbols.undefined.iter().copied())?,
        }
        self.add_directives(parsed);
        Ok(())
    }

    pub fn references(&mut self, ids: impl Iterator<Item = usize>) -> Result<()> {
        for id in ids {
            self.reference(id)?;
        }
        Ok(())
    }

    /// Queue the libraries `parsed` names, and add its fallbacks.
    pub fn add_directives(&mut self, parsed: &Parsed) {
        self.queue_libraries(&parsed.libraries);
        self.selection.read.extend(parsed.suppresses.iter().copied());
        self.selection.declare(&parsed.alternates);
    }

    pub fn queue_libraries(&mut self, libraries: &[usize]) {
        for &library in libraries {
            self.queue_library(library);
        }
    }

    pub fn queue_library(&mut self, library: usize) {
        if self.selection.read.insert(library) {
            self.tasks.push_back(Task::Library(library));
        }
    }
}
