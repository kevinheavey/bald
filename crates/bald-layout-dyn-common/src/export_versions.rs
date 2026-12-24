//! GNU export identities inherited from the libraries selection retained.
use bald_dynamic::{DsoRefKind, SharedObject};
use bald_input_types::{FileRef, GlobalId, InputSymbolId};
use bald_resolve_types::{Definition, Resolution};
use bald_script_sections::Sections;
use rustc_hash::{FxHashMap, FxHashSet};

/// The selected global for this section definition, if it is another
/// spelling of the same symbol. A matching basename alone is insufficient.
#[inline]
pub fn section_alias(files: &[FileRef], resolution: &Resolution, id: GlobalId, def: InputSymbolId) -> Option<GlobalId> {
    let slot = def.sym.index().checked_sub(files[def.file.index()].first_global)?;
    let &other = resolution.file_globals[def.file.index()].get(slot)?;
    let selected = &resolution.globals[other.index()];
    (other != id
        && selected.def.section() == Some(def)
        && selected.name().split(|&b| b == b'@').next()
            == resolution.globals[id.index()].name().split(|&b| b == b'@').next())
    .then_some(other)
}

/// The global an executable exports for `gidx`: a plain name `foo@@V`
/// answers is only that definition's lookup alias, and the versioned global
/// is the one to export.
#[inline]
pub fn exported_spelling(files: &[FileRef], resolution: &Resolution, gidx: GlobalId) -> GlobalId {
    if resolution.is_defsym_alias(gidx) {
        return gidx;
    }
    if let Definition::Section(r) = resolution.globals[gidx.index()].def
        && (resolution.globals[gidx.index()].version_alias || files[r.file.index()].versioned_globals)
        && let Some(canonical) = section_alias(files, resolution, gidx, r)
    {
        return canonical;
    }
    gidx
}
/// The default versions (`name@@version`) in the objects that have any. An
/// object's names are read on the first question about it.
pub struct DefaultVersions<'a, 'link> {
    files: &'a [FileRef<'link>],
    resolution: &'a Resolution<'link>,
    /// By file and unversioned name, the symbols in index order.
    symbols: FxHashMap<usize, FxHashMap<&'link [u8], Vec<usize>>>,
}

impl<'a, 'link> DefaultVersions<'a, 'link> {
    pub fn new(files: &'a [FileRef<'link>], resolution: &'a Resolution<'link>) -> Self {
        Self { files, resolution, symbols: FxHashMap::default() }
    }

    /// An exported default version of this particular symbol, rather than a
    /// different versioned name that happens to live in the same object.
    pub fn alias(&mut self, id: GlobalId) -> Option<GlobalId> {
        let global = &self.resolution.globals[id.index()];
        let Definition::Section(def) = global.def else {
            return None;
        };
        let file = self.files[def.file.index()];
        if !file.versioned_globals {
            return None;
        }
        let symbol = &file.symbols[def.sym.index()];
        let versions = self.symbols.entry(def.file.index()).or_insert_with(|| default_versions(file));
        versions.get(global.name())?.iter().find_map(|&index| {
            let candidate = &file.symbols[index];
            (candidate.st_shndx == symbol.st_shndx && candidate.st_value == symbol.st_value)
                .then(|| self.resolution.lookup_idx(file.sym_name(candidate)))
                .flatten()
        })
    }
}

fn default_versions<'link>(file: FileRef<'link>) -> FxHashMap<&'link [u8], Vec<usize>> {
    let mut versions: FxHashMap<&[u8], Vec<usize>> = FxHashMap::default();
    for (index, symbol) in file.symbols.iter().enumerate().skip(file.first_global) {
        let name = file.sym_name(symbol);
        let Some(first) = bald_byte_search::find(b'@', name).filter(|_| !symbol.is_undef()) else {
            continue;
        };
        // A name may itself contain `@@`: each one can end the unversioned name.
        for at in first..name.len().saturating_sub(2) {
            if name[at..].starts_with(b"@@") {
                versions.entry(&name[..at]).or_default().push(index);
            }
        }
    }
    versions
}

/// A declared output version alone does not bind an unloaded provider's reference.
pub fn lookup_export(
    resolution: &Resolution<'_>,
    name: &[u8],
    script: Option<&bald_version_script::VersionScript>,
    lld: bool,
    dsos: &[SharedObject<'_>],
) -> Option<GlobalId> {
    resolution.lookup_idx(name).or_else(|| {
        let script = script.filter(|_| lld)?;
        let (base, version) = super::split_symver(name);
        let (version, false) = version? else { return None };
        // The cheap tests first: most library keys name a version the script
        // does not declare, or a base nothing defines.
        script.node_named(version)?;
        let id = resolution.lookup_idx(base)?;
        if !dsos.iter().any(|dso| dso.definition(name).is_some()) {
            return None;
        }
        let global = &resolution.globals[id.index()];
        let matches = match super::split_symver(global.name()).1 {
            Some((bound, true)) => bound == version,
            None => matches!(script.classify(base), Some(bald_version_script::ExportVersion::Node(node))
                if script.nodes()[node].name().is_some_and(|bound| bound == version)),
            Some((_, false)) => false,
        };
        matches.then_some(id)
    })
}
/// DSO-only PROVIDE demand does not turn a versioned definition into a
/// base-name override. Actual regular declarations and forced references do.
fn versioned_only(dsos: &[&SharedObject<'_>], name: &[u8]) -> bool {
    let mut definitions = dsos.iter().filter_map(|dso| dso.definition(name)).peekable();
    definitions.peek().is_some() && definitions.all(|symbol| symbol.version.is_some())
}
pub fn finish(
    dsos: &[&SharedObject<'_>],
    resolution: &Resolution<'_>,
    script: Option<&Sections>,
    (exports, library_exports): (&mut Vec<GlobalId>, usize),
    versions: &mut FxHashMap<GlobalId, (Vec<u8>, bool)>,
) {
    if let Some(script) = script {
        let provides: FxHashSet<_> =
            script.symbols().into_iter().filter_map(|(name, provide, _)| provide.then_some(name)).collect();
        let mut local: FxHashSet<_> = exports[library_exports..]
            .iter()
            .copied()
            .filter(|id| {
                let global = &resolution.globals[id.index()];
                matches!(global.def, Definition::LinkerDefined)
                    && global.strong_reference().is_none()
                    && provides.contains(global.name())
                    && versioned_only(dsos, global.name())
            })
            .collect();
        if !local.is_empty() {
            let referenced: FxHashSet<_> = (dsos.iter().flat_map(|dso| dso.refs.iter()))
                .filter(|r| !r.versioned && r.kind != DsoRefKind::Needed && provides.contains(r.name))
                .map(|r| r.name)
                .collect();
            local.retain(|id| !referenced.contains(resolution.globals[id.index()].name()));
            // One pass over dense input maps handles weak declarations too,
            // without a per-PROVIDE scan of every object's symbol table.
            for id in resolution.file_globals.iter().flat_map(|map| map.iter()) {
                local.remove(id);
                if local.is_empty() {
                    break;
                }
            }
            exports.retain(|id| {
                if local.contains(id) {
                    versions.remove(id);
                    false
                } else {
                    true
                }
            });
        }
    }
    if !resolution.start_stop_defined.is_empty() {
        let markers: FxHashSet<_> = resolution.start_stop_defined.iter().copied().collect();
        for id in exports.iter().copied().filter(|id| markers.contains(id)) {
            if versions.contains_key(&id) {
                continue;
            }
            let name = resolution.globals[id.index()].name();
            if let Some(version) = dsos.iter().find_map(|dso| dso.definition(name)).and_then(|sym| sym.version) {
                versions.insert(id, (version.to_vec(), true));
            }
        }
    }
}
