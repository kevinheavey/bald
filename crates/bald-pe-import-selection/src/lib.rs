#![forbid(unsafe_code)]

//! Which imports a link's references use.

pub mod chosen;

use bald_coff_archive::ShortImport;
use bald_pe_names::names;
use chosen::Chosen;
use rustc_hash::FxHashMap;

pub struct ImportSelection<'a> {
    pub alternate_names: &'a FxHashMap<&'a [u8], &'a [u8]>,
    pub defined: &'a names::NameMap<'a, ()>,
    pub coff_weak: &'a FxHashMap<&'a [u8], &'a [u8]>,
    /// By the import's name.
    pub available: &'a FxHashMap<&'a [u8], &'a ShortImport>,
    /// What long chains of the two maps' aliases lead to: an import, and
    /// whether to its slot.
    pub ends: bald_pe_names::chains::Ends<Option<(&'a ShortImport, bool)>>,
    pub chosen: &'a mut Chosen,
}

/// The import that `name` leads to, if any, and whether to its slot.
pub fn import_of<'a>(name: &[u8], selection: &ImportSelection<'a>) -> Option<(&'a ShortImport, bool)> {
    let step = |current| {
        // A real definition or a COFF auxiliary weak alias wins over a
        // `/ALTERNATENAME` directive at every point in an alias chain.
        if selection.defined.contains_key(current) {
            return Err(None);
        }
        if let Some(&next) = selection.coff_weak.get(current) {
            return Ok(next);
        }
        let slot = current.strip_prefix(b"__imp_").and_then(|base| selection.available.get(base));
        if let Some(&import) = slot.or_else(|| selection.available.get(current)) {
            return Err(Some((import, slot.is_some())));
        }
        selection.alternate_names.get(current).copied().ok_or(None)
    };
    let aliases = || selection.coff_weak.keys().chain(selection.alternate_names.keys()).copied();
    // A cycle has no defined destination and remains unresolved.
    selection.ends.follow(name, None, step, aliases)
}

/// Whether `name` leads to an import, which is then kept.
pub fn select_import(name: &[u8], selection: &mut ImportSelection<'_>) -> bool {
    let found = import_of(name, selection);
    if let Some((import, slot)) = found {
        selection.chosen.add(import, slot);
    }
    found.is_some()
}
