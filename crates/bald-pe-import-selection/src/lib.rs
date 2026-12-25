#![forbid(unsafe_code)]

//! Which imports a link's references use.

use bald_coff_archive::{IMPORT_TYPE_CODE, ShortImport};
use bald_pe_import as import;
use bald_pe_names::names;
use bstr::BString;
use rustc_hash::{FxHashMap, FxHashSet};

pub struct ImportSelection<'a> {
    pub alternate_names: &'a FxHashMap<&'a [u8], &'a [u8]>,
    pub defined: &'a names::NameMap<'a, ()>,
    pub coff_weak: &'a FxHashMap<&'a [u8], &'a [u8]>,
    /// By the import's name.
    pub available: &'a FxHashMap<&'a [u8], &'a ShortImport>,
    /// What long chains of the two maps' aliases lead to: an import, and
    /// whether to its slot.
    pub ends: bald_pe_names::chains::Ends<Option<(&'a ShortImport, bool)>>,
    pub needed: &'a mut Vec<import::Needed>,
    pub needed_seen: &'a mut FxHashSet<BString>,
    pub thunk_symbols: &'a mut Vec<BString>,
    pub thunk_seen: &'a mut FxHashSet<BString>,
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

pub fn select_import(name: &[u8], selection: &mut ImportSelection<'_>) -> bool {
    let found = import_of(name, selection);
    found.is_some_and(|found| add_import(found, selection))
}

/// Keep `import`, whose slot or else its function is used.
pub fn add_import((import, slot): (&ShortImport, bool), selection: &mut ImportSelection<'_>) -> bool {
    let base = import.name.as_slice();
    if !selection.needed_seen.contains(base) {
        selection.needed_seen.insert(BString::from(base));
        selection.needed.push(import::Needed {
            dll: import.dll.clone(),
            symbol: BString::from(base),
            name: import.import_name.clone(),
            hint: import.ordinal_or_hint,
            by_ordinal: import.ordinal().is_some(),
        });
    }
    // A bare code reference (no __imp_ prefix) needs a thunk. A forced
    // data import has no relocation to resolve, but still keeps its
    // IAT entry and import descriptor live.
    if !slot && import.import_type == IMPORT_TYPE_CODE && !selection.thunk_seen.contains(base) {
        selection.thunk_seen.insert(BString::from(base));
        selection.thunk_symbols.push(BString::from(base));
    }
    true
}
