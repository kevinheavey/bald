//! Borrow input views; expand archive catalogs only once ranks are planned.
use crate::{Batch, Catalog, Insertion, Insertions, Names, Part, kind};
use bald_input_storage::LinkStorage;
use bald_input_types::{GsymMeta, LazyRows, LazySym, RawInput};
use rustc_hash::{FxHashMap, FxHashSet};

pub(super) enum Source<'a> {
    Archive(u32, Names<'a>),
    Dso(u32, String),
    Opaque(u32, &'a str, bool),
    Symbols(u32, LazyRows<'a>, &'a [GsymMeta], bool),
}

pub fn capture<'a>(par: &bald_par::Par, indexes: &Catalog<'a>, raw: &[RawInput<'a>]) -> Insertions<'a> {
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
                if !archive.is_empty()
                    && let Some(names) = indexes.get(par, archive)
                {
                    previous_archive = Some(archive);
                    if archives.insert(archive) {
                        out.deferred.push(Source::Archive(position, names));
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
        self.materialize(par, dsos);
    }
    fn materialize(&mut self, par: &bald_par::Par, dsos: &[bald_dynamic::SharedObject<'a>]) {
        use bald_par::ParIteratorExt;
        use rayon::prelude::*;
        // Build one name index rather than searching every DSO for every source.
        let mut dso_names = FxHashMap::default();
        for dso in dsos {
            dso_names.entry(dso.name.as_str()).or_insert(dso);
        }
        let sources = std::mem::take(&mut self.deferred);
        let batches = par
            .into_iter(sources)
            .with_max_len(1)
            .map_par(|par, source| match source {
                Source::Opaque(..) => Batch::empty(),
                Source::Dso(position, name) => {
                    dso_names.get(name.as_str()).map_or_else(Batch::empty, |dso| crate::dso_names(par, position, dso))
                }
                Source::Archive(position, names) => Batch::Archive(position, names),
                Source::Symbols(position, symbols, metadata, lazy) => symbol_names(position, symbols, metadata, lazy),
            })
            .collect();
        self.append(par, batches);
        self.parts.sort_by_key(|part| match part {
            Part::Member(position, _) | Part::Object(position, _) => *position,
            Part::Names(range, _) => self.names[range.start].0,
        });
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

fn symbol_names<'a>(position: u32, symbols: LazyRows<'a>, metadata: &'a [GsymMeta], lazy: bool) -> Batch<'a> {
    if lazy && let Some(member) = crate::MemberDefinitions::new(symbols, metadata) {
        return Batch::Member(position, member);
    }
    let mut names = Vec::with_capacity(symbols.len());
    for (index, symbol) in symbols.iter().enumerate() {
        let (name, undefined, weak) = match symbol {
            LazySym::Def(name) => (*name, false, true),
            LazySym::StrongDef(name) | LazySym::Common(name) => (*name, false, false),
            LazySym::StrongUndef(name) => (*name, true, false),
            LazySym::WeakUndef(name) => (*name, true, true),
        };
        if lazy && undefined {
            continue;
        }
        let meta = (metadata.len() == symbols.len()).then(|| &metadata[index]);
        names.push((position, name, if lazy { Insertion::Lazy } else { kind(undefined, weak) }, meta));
    }
    Batch::Rows(names, if metadata.len() == symbols.len() { metadata.as_ptr() as usize } else { 0 })
}

#[cfg(test)]
mod tests;
