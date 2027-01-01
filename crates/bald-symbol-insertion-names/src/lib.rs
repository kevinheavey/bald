#![forbid(unsafe_code)]

//! The names lld inserts into its symbol table, collected at parse time
//! before extraction and wrapping rewrite file maps.
pub mod deferred;
use bald_dynamic::DsoRefKind;
use bald_input_archive_index::catalog::{Catalog, Names};
use bald_input_types::{FileRef, GsymMeta, LazySym, RawInput};
use rustc_hash::FxHashSet;
/// How an input inserts a name into lld's symbol table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Insertion {
    Defined = 0,
    /// An archive member's definition, available to extract.
    Lazy = 1,
    StrongUndef = 2,
    WeakUndef = 3,
}
impl Insertion {
    /// The steering bit this insertion sets on its name (see `Slot`).
    pub fn steering(self) -> u8 {
        match self {
            Self::Lazy => AVAILABLE,
            Self::StrongUndef => DEMANDED,
            Self::Defined | Self::WeakUndef => 0,
        }
    }
}
/// Steering bits: a name loads its first defining member once it is both
/// available lazily and demanded by a strong reference.
const AVAILABLE: u8 = 1;
pub const DEMANDED: u8 = 2;
pub const LOADS: u8 = AVAILABLE | DEMANDED;
pub fn kind(undefined: bool, weak: bool) -> Insertion {
    if !undefined {
        Insertion::Defined
    } else if weak {
        Insertion::WeakUndef
    } else {
        Insertion::StrongUndef
    }
}
/// (input position, name, insertion kind, the name's parse-time hashes);
/// a 32-bit position keeps millions of these at 32 bytes.
pub type Name<'a> = (u32, &'a [u8], Insertion, Option<&'a GsymMeta>);

/// The names lld inserts, in input order. An input object's names are its
/// own globals. Both these and deferred member definitions can use the
/// global ids assigned by resolution while retaining the original order.
#[derive(Default)]
pub struct Insertions<'a> {
    pub names: Vec<Name<'a>>,
    pub parts: Vec<Part<'a>>,
    deferred: Vec<deferred::Source<'a>>,
}

/// The definitions an archive member inserts while still lazy. A deferred
/// source has the symbol kinds, lengths and name hashes in its metadata.
/// Retain the original row numbers, since loaded members already have the
/// global ids for those rows. Fetch spellings only for name-dependent cases.
#[derive(Clone, Copy)]
pub struct MemberDefinitions<'a> {
    source: &'a bald_input_types::LazyRowSource<'a>,
    rows: &'a [GsymMeta],
    count: u32,
}

impl<'a> MemberDefinitions<'a> {
    fn new(symbols: bald_input_types::LazyRows<'a>, rows: &'a [GsymMeta]) -> Option<Self> {
        let bald_input_types::LazyRows::Deferred(source) = symbols else { return None };
        // Keep splitting large members into bounded parallel jobs.
        if rows.len() != symbols.len() || rows.len() > NAMES_PER_PART {
            return None;
        }
        let mut count = 0;
        for row in rows {
            count += u32::from(row.lazy_kind()?.is_definition());
        }
        Some(Self { source, rows, count })
    }

    pub fn entries(&self) -> impl Iterator<Item = (usize, &'a GsymMeta)> {
        self.rows
            .iter()
            .enumerate()
            .filter(|(_, row)| row.lazy_kind().is_some_and(bald_input_types::LazyKind::is_definition))
    }

    pub fn metadata(&self) -> &'a [GsymMeta] {
        self.rows
    }

    pub fn contains(&self, name: &[u8]) -> bool {
        self.source.definitions(|len| len == name.len()).any(|spelling| spelling == name)
    }

    pub fn name(&self, index: usize) -> &'a [u8] {
        bald_input_types::LazyRows::Deferred(self.source).rows()[index].name()
    }
}

#[derive(Clone)]
pub enum Part<'a> {
    Member(u32, MemberDefinitions<'a>),
    /// A run of `Insertions::names`, and the address of the metadata rows
    /// their `GsymMeta`s point into when they are one member's (else 0).
    Names(std::ops::Range<usize>, usize),
    /// An input object at this position.
    Object(u32, FileRef<'a>),
}

/// Runs longer than this are split: one indexed archive can name hundreds
/// of thousands of symbols, each looked up in a parallel pass by part.
pub const NAMES_PER_PART: usize = 1 << 13;

impl<'a> Part<'a> {
    pub fn len(&self) -> usize {
        match self {
            Part::Member(_, member) => member.count as usize,
            Part::Names(range, _) => range.len(),
            Part::Object(_, file) => file.symbols.len() - file.first_global,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl<'a> Insertions<'a> {
    /// Names already materialized, in input order.
    pub fn from_names(names: Vec<Name<'a>>) -> Self {
        let parts = (0..names.len())
            .step_by(NAMES_PER_PART)
            .map(|start| Part::Names(start..(start + NAMES_PER_PART).min(names.len()), 0))
            .collect();
        Self { names, parts, ..Default::default() }
    }
}

pub fn names<'a>(par: &bald_par::Par, indexes: &Catalog<'a>, raw: &[RawInput<'a>]) -> Insertions<'a> {
    use bald_par::ParIteratorExt;
    use rayon::prelude::*;
    // Only the first member of an indexed archive contributes, with the
    // whole index: decide that in input order, then collect in parallel.
    enum Source<'a> {
        Skip,
        /// The archive whose recorded index this member stands for; its
        /// names are split out in the parallel pass.
        Index(Names<'a>),
        Own,
    }
    let mut archives = FxHashSet::default();
    let mut direct_objects = raw.len() <= NAMES_PER_PART;
    let sources: Vec<Source<'a>> = (raw.iter())
        .map(|unit| {
            let member = match unit {
                RawInput::Object(_) => return Source::Own,
                RawInput::Member(member) => member,
                RawInput::Lto(_) | RawInput::Dso(_) => {
                    direct_objects = false;
                    return Source::Own;
                }
            };
            direct_objects = false;
            let archive = &member.name[..member.archive_name_len as usize];
            if archive.is_empty() {
                return Source::Own;
            }
            if archives.contains(archive) {
                return Source::Skip;
            }
            if let Some(names) = indexes.get(par, archive) {
                archives.insert(archive);
                Source::Index(names)
            } else {
                Source::Own
            }
        })
        .collect();
    // Direct objects already carry their lazy name view; small homogeneous
    // input sets need no archive counting or name-materialization passes.
    if direct_objects {
        let parts = raw
            .iter()
            .enumerate()
            .filter_map(|(position, unit)| match unit {
                RawInput::Object(file) if file.symbols.len() > file.first_global => {
                    Some(Part::Object(u32::try_from(position).expect("fewer than 2^32 inputs"), file))
                }
                RawInput::Object(_) | RawInput::Lto(_) | RawInput::Member(_) | RawInput::Dso(_) => None,
            })
            .collect();
        return Insertions { names: Vec::new(), parts, ..Default::default() };
    }
    let batches = par
        .iter(raw)
        .zip(sources)
        .enumerate()
        .map_par(|par, (position, (unit, source))| {
            let position = u32::try_from(position).expect("fewer than 2^32 inputs");
            match (unit, source) {
                (_, Source::Skip) | (RawInput::Lto(_), Source::Own) => Batch::empty(),
                (_, Source::Index(names)) => Batch::Archive(position, names),
                (RawInput::Object(file), Source::Own) => Batch::Object(position, file),
                (RawInput::Member(member), Source::Own) => {
                    let rows = member.symbols.metadata();
                    let has_meta = rows.len() == member.symbols.lazy().len();
                    let names = member
                        .symbols
                        .rows()
                        .iter()
                        .enumerate()
                        .filter_map(|(i, symbol)| match symbol {
                            LazySym::Def(n) | LazySym::StrongDef(n) | LazySym::Common(n) => {
                                Some((position, *n, Insertion::Lazy, has_meta.then(|| &rows[i])))
                            }
                            LazySym::StrongUndef(_) | LazySym::WeakUndef(_) => None,
                        })
                        .collect();
                    Batch::Rows(names, if has_meta { rows.as_ptr() as usize } else { 0 })
                }
                (RawInput::Dso(dso), Source::Own) => dso_names(par, position, dso),
            }
        })
        .collect();
    let mut out = Insertions::default();
    out.append(par, batches);
    out
}

fn dso_names<'a>(par: &bald_par::Par, position: u32, dso: &bald_dynamic::SharedObject<'a>) -> Batch<'a> {
    let mut symbols: Vec<_> = dso
        .defs
        .iter(par)
        .map(|(&name, symbol)| (dso.definition_index(symbol), name, Insertion::Defined))
        .chain(
            dso.refs
                .iter()
                .filter(|r| r.kind != DsoRefKind::Needed)
                .map(|r| (r.symbol_index, r.name, kind(true, r.kind == DsoRefKind::Weak))),
        )
        .collect();
    symbols.sort_unstable_by_key(|symbol| symbol.0);
    Batch::Rows(symbols.into_iter().map(|(_, name, kind)| (position, name, kind, None)).collect(), 0)
}

enum Batch<'a> {
    Member(u32, MemberDefinitions<'a>),
    Object(u32, FileRef<'a>),
    Archive(u32, Names<'a>),
    Rows(Vec<Name<'a>>, usize),
}

impl Batch<'_> {
    fn empty() -> Self {
        Self::Rows(Vec::new(), 0)
    }
}

impl<'a> Insertions<'a> {
    /// Plan parts and runs together. A large archive is split into parallel
    /// jobs directly over its name slices, without building another table.
    fn append(&mut self, par: &bald_par::Par, batches: Vec<Batch<'a>>) {
        use rayon::iter::Either;
        let mut offsets = vec![0usize];
        let mut runs = Vec::new();
        let start = self.names.len();
        for batch in &batches {
            let mut part = |run, len: usize, rows| {
                let at = *offsets.last().unwrap();
                let next = at.checked_add(len).expect("too many insertion names");
                self.parts.push(Part::Names(start + at..start + next, rows));
                offsets.push(next);
                runs.push(run);
            };
            match batch {
                Batch::Member(position, member) => {
                    if member.count != 0 {
                        self.parts.push(Part::Member(*position, *member));
                    }
                }
                Batch::Object(position, file) => {
                    if file.symbols.len() > file.first_global {
                        self.parts.push(Part::Object(*position, file));
                    }
                }
                Batch::Archive(position, names) => {
                    for chunk in names.chunks(NAMES_PER_PART) {
                        let run = chunk.iter().map(move |&name| (*position, name, Insertion::Lazy, None));
                        part(Either::Left(run), chunk.len(), 0);
                    }
                }
                Batch::Rows(names, rows) => {
                    for chunk in names.chunks(NAMES_PER_PART) {
                        part(Either::Right(chunk.iter().copied()), chunk.len(), *rows);
                    }
                }
            }
        }
        par.extend(&mut self.names, bald_parallel_write::runs::ordered(par.into_iter(runs), &|i| offsets[i]));
    }
}
