#![forbid(unsafe_code)]

//! What an lld-link selection walk reads: the command line's inputs, and what
//! parsing an object does to the walk.
use bald_coff_directive_option::DirectiveOption;
use bald_pe_extract_fresh::rounds::Alternate;
use bald_pe_extract_level::providers::Member;
use bald_pe_extract_types::{ArchiveSymbols, ParsedCoff};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashSet;
use std::sync::Arc;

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
pub fn weak_ids(symbols: &ArchiveSymbols) -> &[usize] {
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

/// What a first stage reads besides its libraries' names, which do not
/// change: the names defined ahead, the command line (each object's
/// symbols, the libraries it queues and its fallbacks), the command line's
/// `/DEFAULTLIB`s, and the fetches not to make.
#[derive(Clone, PartialEq)]
pub struct Inputs {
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
pub type FirstInputs<'r, 's> = (&'r [usize], &'r [Step<'s>], &'r [usize], &'r FxHashSet<(Member, usize)>);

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
    pub fn of(
        par: &bald_par::Par,
        (defined, command_line, deferred, banned): FirstInputs<'_, '_>,
        late: (&[usize], &[usize], bool),
    ) -> Self {
        let command_line = (par.iter(command_line).with_min_len(256))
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

    /// Whether a walk reading `self` reaches a point as one reading `saved`:
    /// one after the late roots, if `late`.
    pub fn reach(&self, saved: &Self, late: bool) -> bool {
        self.defined == saved.defined
            && self.command_line == saved.command_line
            && self.deferred == saved.deferred
            && self.banned == saved.banned
            && (!late || self.late == saved.late)
    }
}
