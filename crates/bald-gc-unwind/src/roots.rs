//! The sections that a link keeps whatever refers to them.

use bald_gc_pre::{FdeRecords, GcPre};
use bald_input_types::{FileId, FileRef, InputSectionId, ObjectFile, SymbolId};
use rayon::prelude::*;

/// What [`mark_roots`] asks and does.
pub trait Roots {
    /// Whether the link keeps this section.
    fn is_root(&self, section: InputSectionId) -> bool;
    /// Mark a root. Returns whether it is newly marked.
    fn mark(&mut self, section: InputSectionId) -> bool;
}

/// Mark the roots among these sections, and list what is newly marked.
pub fn mark_roots<R: Roots>(sections: &[InputSectionId], worklist: &mut Vec<InputSectionId>, roots: &mut R) {
    for &section in sections {
        if roots.is_root(section) && roots.mark(section) {
            worklist.push(section);
        }
    }
}

/// What the names in a link's options stand for.
pub trait Named {
    /// The section that defines the symbol of this name.
    fn defined(&self, name: &[u8]) -> Option<InputSectionId>;
    /// What a `__start_` or `__stop_` marker of this name selects.
    fn selected(&self, name: &[u8]) -> &[InputSectionId];
}

/// Add the sections that these names keep, whatever refers to them.
pub fn named_roots<N: Named>(names: &[&[u8]], named: &N, roots: &mut Vec<InputSectionId>) {
    for name in names {
        named_root(name, named, roots);
    }
}

fn named_root<N: Named>(name: &[u8], named: &N, roots: &mut Vec<InputSectionId>) {
    if let Some(section) = named.defined(name) {
        roots.push(section);
    }
    // A marker named so (`--defsym a=__start_foo`) keeps its sections.
    roots.extend_from_slice(named.selected(name));
}

/// BFD cannot attach an undefined input PC symbol to a conditional FDE edge.
/// Its ordinary reference keeps the resolved function alive instead. Local or
/// input-defined symbols retain the usual function -> FDE direction.
/// `section_of` gives the section that a symbol of a file's records leads to.
pub fn gnu_frame_roots(
    par: &bald_par::Par,
    pre: &GcPre<'_>,
    files: &[FileRef<'_>],
    section_of: impl Fn(FileId, SymbolId) -> Option<InputSectionId> + Sync,
) -> Vec<InputSectionId> {
    if pre.fde_groups.is_empty() {
        return Vec::new();
    }
    // Such symbols are rare, so only finding them takes the pool.
    (par.iter(&pre.fdes).enumerate())
        .flat_map_iter(|(index, &records)| {
            let file = FileId::from_usize_unchecked(index);
            undefined_functions(files[index], FdeRecords::new(records), &|symbol| section_of(file, symbol))
        })
        .collect()
}

/// The functions of these records whose symbols the file itself leaves undefined.
fn undefined_functions<F>(object: &ObjectFile<'_>, records: FdeRecords<'_>, section_of: &F) -> Vec<InputSectionId>
where
    F: Fn(SymbolId) -> Option<InputSectionId>,
{
    let mut found = Vec::new();
    for (symbol, _) in records {
        let index = symbol.index();
        if index >= object.first_global
            && object.symbols[index].is_undef()
            && let Some(section) = section_of(symbol)
        {
            found.push(section);
        }
    }
    found
}
