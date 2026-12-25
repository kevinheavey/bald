//! The table and the reports of a real link.
use bald_input_types::FileRef;
use bald_resolve_binding::Collision;
use bald_resolve_occ::{FileOccurrences, Lookahead, Occ, OccName, WrappedOccurrence};
use bald_resolve_shard_state::ShardGlobalId;
use bald_resolve_shard_state::first_uses::FirstUses;
use bald_resolve_types::{Definition, Global};
use rustc_hash::FxHashMap;
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicU32, Ordering};

use crate::{Inputs, Occurrence, Report, Table, same_absolute};

/// The names of all files, as phase 1 found them.
#[derive(Clone, Copy)]
pub struct Names<'a, 'link> {
    pub files: &'a [FileRef<'link>],
    pub per_file: &'a [FileOccurrences<'link>],
    pub wrapped: &'a [Vec<WrappedOccurrence<'link>>],
    /// The number of each keyed name in its shard comes from these.
    pub word_bases: &'a [u32],
    pub word_bits: &'a [u64],
    /// For each file, the slots of its global symbols and the index of the first.
    pub slots: &'a [(&'a [AtomicU32], usize)],
}

/// The symbols of one file, where a walk is.
#[derive(Clone, Copy)]
pub struct Here<'a> {
    occurrences: &'a [Occ],
    /// The slots of its global symbols, and the index of the first.
    slots: &'a [AtomicU32],
    first: usize,
}

impl<'a, 'link> Names<'a, 'link> {
    /// Go to a file, and say where a shard's symbols are in its list.
    /// It writes to `here`, because a new value would cost two instructions more in each call.
    #[inline(always)]
    pub fn enter(&self, file: usize, shard: usize, here: &mut Here<'a>) -> (usize, usize) {
        let (occurrences, offsets) = self.per_file[file];
        here.occurrences = occurrences;
        (here.slots, here.first) = self.slots[file];
        (offsets[shard] as usize, offsets[shard + 1] as usize)
    }

    /// Whether the file has sections that the linker leaves out.
    #[inline(always)]
    pub fn excludes<const EXCLUDE: bool>(&self, file: usize, lld: bool) -> bool {
        EXCLUDE && self.files[file].section_features.has_excluded(lld)
    }

    /// Number a symbol of the shard whose first name has the number `base`.
    #[inline(always)]
    pub fn number(&self, here: &Here<'_>, base: u32, at: usize) -> Occurrence {
        let occ = &here.occurrences[at];
        let symbol = occ.sym as usize;
        // This (file, symbol)'s name, and so its slot, belongs to this shard alone.
        let slot = &here.slots[symbol - here.first];
        let local = if occ.keyed() {
            keyed_local(slot.load(Ordering::Relaxed), base, self.word_bases, self.word_bits)
        } else {
            occ.local()
        };
        let id = ShardGlobalId::from_u32(local);
        slot.store(id.rebase(base).get(), Ordering::Relaxed);
        Occurrence { symbol, id, wrapped: matches!(occ.name(), OccName::Wrapped { .. }) }
    }

    /// Rebuild a symbol's name from the string table (phase 1 stored only its
    /// length). --wrap renames live in the side list.
    #[inline(always)]
    pub fn name(&self, file: usize, here: &Here<'_>, at: usize) -> &'link [u8] {
        let occ = &here.occurrences[at];
        match occ.name() {
            OccName::Wrapped { index } => {
                let wrapped = &self.wrapped[file][index];
                debug_assert_eq!(wrapped.sym, occ.sym);
                wrapped.name
            }
            OccName::Original { len: 0, .. } => b"",
            OccName::Original { len, .. } => {
                let obj = self.files[file];
                let start = obj.symbols[occ.sym as usize].st_name as usize;
                &obj.strtab[start..start + len]
            }
        }
    }
}

/// One shard's part of the global table. A global is written at the first
/// symbol of its name.
pub struct Region<'a, 'link, const EXCLUDE: bool> {
    names: Names<'a, 'link>,
    shard: usize,
    /// The global number of the shard's first name.
    base: u32,
    lld: bool,
    globals: FirstUses<'a, Global<'link>>,
    /// The file that the walk is in.
    here: Here<'a>,
    /// A walk that fetches memory ahead of this one, if the link runs it.
    ahead: Option<Lookahead<'a, 'link>>,
}

impl<'a, 'link, const EXCLUDE: bool> Region<'a, 'link, EXCLUDE> {
    pub fn new(
        names: Names<'a, 'link>,
        shard: usize,
        base: u32,
        lld: bool,
        globals: &'a mut [MaybeUninit<Global<'link>>],
        ahead: bool,
    ) -> Self {
        let ahead = ahead.then(|| Lookahead::new(names.files, names.per_file, shard));
        let here = Here { occurrences: &[], slots: &[], first: 0 };
        Self { names, shard, base, lld, globals: FirstUses::new(globals), here, ahead }
    }

    /// The globals, once every name had a visit.
    pub fn finish(self) -> &'a mut [Global<'link>] {
        self.globals.finish()
    }
}

impl<'link, const EXCLUDE: bool> Table<'link> for Region<'_, 'link, EXCLUDE> {
    #[inline(always)]
    fn enter(&mut self, file: usize) -> (usize, usize) {
        self.names.enter(file, self.shard, &mut self.here)
    }

    #[inline(always)]
    fn excludes(&self, file: usize) -> bool {
        self.names.excludes::<EXCLUDE>(file, self.lld)
    }

    #[inline(always)]
    fn number(&mut self, _file: usize, at: usize) -> Occurrence {
        if let Some(ahead) = &mut self.ahead {
            ahead.step();
        }
        self.names.number(&self.here, self.base, at)
    }

    #[inline(always)]
    fn global(&mut self, file: usize, at: usize, id: ShardGlobalId) -> &mut Global<'link> {
        let (names, here) = (&self.names, &self.here);
        self.globals.get(id, || Global::undefined(names.name(file, here, at)))
    }
}

/// What a report of a second definition needs, and the reports so far.
pub struct Clashes<'a, 'link> {
    pub inputs: &'a Inputs<'a, 'link>,
    pub names: Names<'a, 'link>,
    pub shard: usize,
    pub real_bindings: &'a FxHashMap<Vec<u8>, bool>,
    pub demangle: bool,
    pub unique_sources: Option<FxHashMap<&'link [u8], &'link str>>,
    /// The first line of each error, with its line break.
    pub errors: Vec<bald_args_diagnostics::ResolveError>,
    /// What the rest of each says.
    pub places: Vec<DefinedTwice>,
}

/// The two definitions of an error in [`Clashes::errors`].
pub struct DefinedTwice {
    /// The first one's file and symbol, or the text for one without them.
    previous: Result<(usize, usize), String>,
    file: usize,
    symbol: usize,
}

/// Add the places to the errors that `limit` leaves room for.
///
/// This waits for the errors of all shards because a source line needs its
/// whole file's line table: most files have names in every shard.
#[cold]
pub fn add_places<'e>(
    files: &[FileRef<'_>],
    errors: impl Iterator<Item = (&'e mut bald_args_diagnostics::ResolveError, DefinedTwice)>,
    limit: usize,
    (demangle, lld): (bool, bool),
) {
    let errors: Vec<_> = errors.collect();
    let last = bald_args_diagnostics::last_shown(errors.iter().map(|(error, _)| error.message.as_str()), limit);
    let lines = bald_undefined_references::lines::LineCache::new(lld);
    let shown = |name: &[u8]| bald_args_diagnostics::symbol_name(name, demangle, lld).into_owned();
    let place = |file, index| bald_undefined_references::lld_definition((files, &lines), (file, index), shown);
    for (error, DefinedTwice { previous, file, symbol }) in errors {
        if last.as_ref().is_none_or(|last| error.message <= *last) {
            let previous = previous.map_or_else(|text| text, |(file, symbol)| place(file, symbol));
            error.message.push_str(&format!("{previous}\n{}", place(file, symbol)));
        }
    }
}

impl<'link> Report<'link> for Clashes<'_, 'link> {
    /// Report the second definition of a name, unless the first one is kept without an error.
    fn report(&mut self, g: &Global<'link>, file: usize, symbol: usize, collision: Collision) {
        let Collision { previous_unique } = collision;
        let Inputs { files, discarded, policy } = *self.inputs;
        let Names { per_file, wrapped, .. } = self.names;
        let (obj, lld_duplicates) = (files[file], policy.lld_duplicates);
        if (lld_duplicates && self.real_bindings.get(g.name()) == Some(&false))
            // A `--just-symbols` address of a section symbol
            // yields to (or is overridden by) a real definition,
            // as in GNU ld, under ld.lld too (LLD #86047).
            || just_section(obj, symbol)
            || matches!(g.def, Definition::Section(previous) if just_section(files[previous.file.index()], previous.sym.index()))
            || same_absolute(files, g.def, obj, symbol, lld_duplicates)
            || lld_duplicates && bald_resolve_shard_state::glibc_thunk_duplicate(&obj, symbol)
        {
            return; // keep the first definition, ignore the rest
        }
        let previous = if previous_unique && g.unique.is_lost() {
            let name = g.unique.lost_file().map_or_else(
                || {
                    self.unique_sources.get_or_insert_with(|| {
                        bald_resolve_shard_state::unique_sources(files, discarded, per_file, wrapped, self.shard)
                    })[g.name()]
                },
                |file| files[file].name,
            );
            Err(format!(">>> defined in {name}"))
        } else {
            g.def.section().map_or_else(
                || Err(">>> defined in <internal>".to_owned()),
                |previous| Ok((previous.file.index(), previous.sym.index())),
            )
        };
        let name = bald_args_diagnostics::symbol_name(g.name(), self.demangle, lld_duplicates);
        let kind = bald_args_diagnostics::ResolveErrorKind::Duplicate;
        self.errors.push(bald_args_diagnostics::ResolveError::new(kind, format!("duplicate symbol: {name}\n")));
        self.places.push(DefinedTwice { previous, file, symbol });
    }
}

fn just_section(file: FileRef<'_>, symbol: usize) -> bool {
    symbol
        .checked_sub(file.first_global)
        .and_then(|global| file.gsym_meta_all().get(global))
        .is_some_and(|meta| meta.flags & bald_input_types::GsymMeta::JUST_SYMBOLS_SECTION != 0)
}

/// Phase 1 tagged the key and recorded it in this shard's bitmap.
#[inline(always)]
fn keyed_local(encoded: u32, base: u32, word_bases: &[u32], word_bits: &[u64]) -> u32 {
    let key = (encoded & !bald_resolve_occ::KEYED) as usize;
    bald_resolve_names::global_of_known_key(word_bases, word_bits, key) - base
}
