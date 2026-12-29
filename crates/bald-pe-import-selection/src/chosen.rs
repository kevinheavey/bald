//! The imports that a link has found so far.

use bald_coff_archive::{IMPORT_TYPE_CODE, ShortImport};
use bald_pe_import::Needed;
use bstr::BString;
use rustc_hash::FxHashSet;

/// The imports that something uses, each once, and the names whose use calls a thunk.
#[derive(Default)]
pub struct Chosen {
    pub needed: Vec<Needed>,
    needed_seen: FxHashSet<BString>,
    pub thunk_symbols: Vec<BString>,
    thunk_seen: FxHashSet<BString>,
}

impl Chosen {
    /// Keep `import`, whose slot or else its function is used.
    pub fn add(&mut self, import: &ShortImport, slot: bool) {
        if !self.needed_seen.contains(&import.name) {
            self.needed_seen.insert(import.name.clone());
            self.needed.push(needed(import));
        }
        // A bare code reference (no __imp_ prefix) needs a thunk. A forced
        // data import has no relocation to resolve, but still keeps its
        // IAT entry and import descriptor live.
        if !slot && import.import_type == IMPORT_TYPE_CODE {
            self.add_thunk(&import.name);
        }
    }

    pub fn add_thunk(&mut self, name: &BString) {
        if !self.thunk_seen.contains(name) {
            self.thunk_seen.insert(name.clone());
            self.thunk_symbols.push(name.clone());
        }
    }

    pub fn needs(&self, name: &BString) -> bool {
        self.needed_seen.contains(name)
    }
}

/// The row of the import table for a record of an import library.
fn needed(import: &ShortImport) -> Needed {
    Needed {
        dll: import.dll.clone(),
        symbol: import.name.clone(),
        name: import.import_name.clone(),
        hint: import.ordinal_or_hint,
        by_ordinal: import.ordinal().is_some(),
    }
}

/// The imports from the DLLs in `late`, which are loaded at the first call, and the others. Each keeps its order.
pub fn split_late(needed: Vec<Needed>, late: &[String]) -> (Vec<Needed>, Vec<Needed>) {
    let (mut delayed, mut early) = (Vec::new(), Vec::new());
    for import in needed {
        if is_late(&import.dll, late) {
            delayed.push(import);
        } else {
            early.push(import);
        }
    }
    (delayed, early)
}

fn is_late(dll: &[u8], late: &[String]) -> bool {
    for name in late {
        if name.as_bytes().eq_ignore_ascii_case(dll) {
            return true;
        }
    }
    false
}
