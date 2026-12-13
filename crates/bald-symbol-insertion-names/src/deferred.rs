//! Borrow input views; expand archive catalogs only once ranks are planned.
use crate::{Insertion, Insertions, NAMES_PER_PART, Name, Part, kind, push_names};
use bald_input_storage::LinkStorage;
use bald_input_types::{GsymMeta, LazyRows, LazySym, RawInput};
use rustc_hash::{FxHashMap, FxHashSet};

pub(super) enum Source<'a> {
    Archive(u32, &'a str),
    Dso(u32, String),
    Opaque(u32, &'a str, bool),
    Symbols(u32, LazyRows<'a>, &'a [GsymMeta], bool),
}

pub fn capture<'a>(par: &bald_par::Par, storage: &'a LinkStorage, raw: &[RawInput<'a>]) -> Insertions<'a> {
    let mut out = Insertions::default();
    let mut archives = FxHashSet::default();
    let mut previous_archive = None;
    for (position, input) in raw.iter().enumerate() {
        let position = u32::try_from(position).expect("fewer than 2^32 inputs");
        match input {
            RawInput::Object(file) => out.parts.push(Part::Object(position, file)),
            RawInput::Member(member) => {
                let archive = &member.name[..member.archive_name_len as usize];
                if previous_archive == Some(archive) || archives.contains(archive) {
                    continue;
                }
                if !archive.is_empty() && storage.has_archive_symbols(par, archive) {
                    previous_archive = Some(archive);
                    if archives.insert(archive) {
                        out.deferred.push(Source::Archive(position, archive));
                    }
                } else {
                    out.deferred.push(Source::Symbols(
                        position,
                        member.symbols.lazy(),
                        member.symbols.metadata(),
                        true,
                    ));
                }
            }
            RawInput::Lto(unit) => {
                if let Some(symbols) = unit.syms {
                    out.deferred.push(Source::Symbols(
                        position,
                        LazyRows::Ready(symbols),
                        unit.meta,
                        unit.archive_name_len != 0,
                    ));
                } else {
                    out.deferred.push(Source::Opaque(position, unit.name, unit.archive_name_len != 0));
                }
            }
            RawInput::Dso(dso) => out.deferred.push(Source::Dso(position, dso.name.clone())),
        }
    }
    out
}

impl<'a> Insertions<'a> {
    pub fn complete(&mut self, symbols: &[(&'a str, &'a [LazySym<'a>], &'a [GsymMeta])]) {
        for source in &mut self.deferred {
            if let Source::Opaque(position, name, lazy) = source
                && let Some((_, syms, meta)) = symbols.iter().find(|(unit, _, _)| unit == name)
            {
                *source = Source::Symbols(*position, LazyRows::Ready(syms), meta, *lazy);
            }
        }
    }

    pub fn materialize_for_link(
        &mut self,
        par: &bald_par::Par,
        storage: &'a LinkStorage,
        dsos: &[bald_dynamic::SharedObject<'a>],
        files: &[bald_input_types::FileRef<'_>],
        resolution: &bald_resolve_types::Resolution<'_>,
    ) {
        if self.parts.is_empty() && self.deferred.is_empty() {
            return;
        }
        // lld's insertion ranks order resolvers only for IFUNCs the output
        // defines (IRELATIVE): one resolver may call another. Imported
        // IFUNCs keep input order and bind after every other import. The
        // storage flag also counts archive members that never load, and
        // LTO inputs only show their types once compiled: ask the
        // resolution which definitions the output really has.
        if !storage.has_ifunc_definitions() || !defines_global_ifunc(par, files, resolution) {
            *self = Self::default();
            return;
        }
        self.materialize(par, storage, dsos);
    }
    fn materialize(&mut self, par: &bald_par::Par, storage: &'a LinkStorage, dsos: &[bald_dynamic::SharedObject<'a>]) {
        use bald_par::ParIteratorExt;
        use rayon::prelude::*;
        // Build one name index rather than searching every DSO for every source.
        let mut dso_names = FxHashMap::default();
        for dso in dsos {
            dso_names.entry(dso.name.as_str()).or_insert(dso);
        }
        include!("deferred/materialize.rs")
    }
}

/// Whether a global binds to an IFUNC definition the output contains.
fn defines_global_ifunc(
    par: &bald_par::Par,
    files: &[bald_input_types::FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
) -> bool {
    use bald_resolve_types::Definition;
    use rayon::prelude::*;
    par.iter(&resolution.globals).with_min_len(1 << 14).enumerate().any(|(index, global)| match global.def {
        Definition::Section(origin) => files
            .get(origin.file.index())
            .and_then(|file| file.symbols.get(origin.sym.index()))
            .is_some_and(|symbol| symbol.sym_type() == bald_elf_types::STT_GNU_IFUNC),
        Definition::LinkerDefined => resolution
            .script_symbol(bald_input_types::GlobalId::from_usize_unchecked(index))
            .is_some_and(|symbol| symbol.sym_type == bald_elf_types::STT_GNU_IFUNC),
        Definition::Common { .. }
        | Definition::Absolute { .. }
        | Definition::WeakUndef
        | Definition::DeferredUndef
        | Definition::Dynamic { .. }
        | Definition::DiscardedCommon { .. } => false,
    })
}

/// How many names `source_names` gives `source`.
fn source_len(
    par: &bald_par::Par,
    storage: &LinkStorage,
    source: &Source<'_>,
    dsos: &FxHashMap<&str, &bald_dynamic::SharedObject<'_>>,
) -> usize {
    match source {
        Source::Opaque(..) => 0,
        Source::Dso(_, name) => dsos.get(name.as_str()).map_or(0, |dso| {
            dso.defs.len() + dso.refs.iter().filter(|r| r.kind != bald_dynamic::DsoRefKind::Needed).count()
        }),
        Source::Archive(_, name) => match storage.archive_symbol_spans(par, name) {
            Some((_, spans)) => spans.len(),
            None => storage.archive_symbols(par, name).map_or(0, |names| names.len()),
        },
        Source::Symbols(_, symbols, _, lazy) => include!("deferred/count.rs"),
    }
}

/// Write `source`'s names into `slot`, which `source_len` sized; returns
/// their metadata rows' address.
fn fill<'a>(
    par: &bald_par::Par,
    storage: &'a LinkStorage,
    source: Source<'a>,
    dsos: &FxHashMap<&str, &bald_dynamic::SharedObject<'a>>,
    slot: &mut [std::mem::MaybeUninit<Name<'a>>],
) -> usize {
    use rayon::prelude::*;
    if let Source::Archive(position, name) = source
        && let Some((bytes, spans)) = storage.archive_symbol_spans(par, name)
    {
        // One index can hold hundreds of thousands of names.
        assert_eq!(spans.len(), slot.len(), "an archive's index changed while written");
        (par.chunks_mut(slot, NAMES_PER_PART).zip(par.chunks(spans, NAMES_PER_PART))).for_each(|(slot, spans)| {
            for (row, &(at, len)) in slot.iter_mut().zip(spans) {
                row.write((position, &bytes[at as usize..at as usize + len as usize], Insertion::Lazy, None));
            }
        });
        return 0;
    }
    let (names, rows) = source_names(par, storage, source, dsos).unwrap_or_default();
    include!("deferred/write.rs");
    rows
}

/// One source's names and their metadata rows' address (0 unless one member's).
fn source_names<'a>(
    par: &bald_par::Par,
    storage: &'a LinkStorage,
    source: Source<'a>,
    dsos: &FxHashMap<&str, &bald_dynamic::SharedObject<'a>>,
) -> Option<(Vec<Name<'a>>, usize)> {
    match source {
        Source::Opaque(..) => None,
        Source::Dso(position, name) => {
            let dso = dsos.get(name.as_str())?;
            let mut symbols: Vec<_> = dso
                .defs
                .iter(par)
                .map(|(&name, symbol)| (dso.definition_index(symbol), name, Insertion::Defined))
                .chain(
                    dso.refs
                        .iter()
                        .filter(|r| r.kind != bald_dynamic::DsoRefKind::Needed)
                        .map(|r| (r.symbol_index, r.name, kind(true, r.kind == bald_dynamic::DsoRefKind::Weak))),
                )
                .collect();
            symbols.sort_unstable_by_key(|symbol| symbol.0);
            Some((symbols.into_iter().map(|(_, name, kind)| (position, name, kind, None)).collect(), 0))
        }
        Source::Archive(position, name) => Some((
            (storage.archive_symbols(par, name).into_iter().flatten())
                .map(|name| (position, name, Insertion::Lazy, None))
                .collect(),
            0,
        )),
        Source::Symbols(position, symbols, metadata, lazy) => include!("deferred/symbols.rs"),
    }
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests;
