//! Definitions in sections that left the link with the section they follow.

use bald_args_diagnostics::{Diagnostics, ResolveError, ResolveErrorKind};
use bald_input_types::{FileId, FileRef, GlobalId};
use bald_resolve_types::{Definition, Global, RANK_STRONG};
use rustc_hash::FxHashMap;

/// Bald ignores these definitions. GNU ld and LLD count them: one is a
/// second definition of a name, and the linker does not define a name itself
/// that has one, so a use of it fails.
#[cold]
pub(crate) fn check(
    diagnostics: &Diagnostics,
    files: &[FileRef<'_>],
    orphans: &[(FileId, u32)],
    file_globals: &[&mut [GlobalId]],
    globals: &mut [Global<'_>],
    errors: &mut Vec<ResolveError>,
    (allow_multiple, lld): (bool, bool),
) {
    let lines = bald_undefined_references::lines::LineCache::new(lld);
    let shown = |name: &[u8]| bald_args_diagnostics::symbol_name(name, diagnostics.demangles(), lld).into_owned();
    let place = |file, symbol| bald_undefined_references::lld_definition((files, &lines), (file, symbol), shown);
    // The first strong orphan of each name that no kept section defines.
    let mut first: FxHashMap<GlobalId, (usize, usize)> = FxHashMap::default();
    for &(file, symbol) in orphans {
        let (file, symbol) = (file.index(), symbol as usize);
        let object = &files[file];
        let id = file_globals[file][symbol - object.first_global];
        let global = &mut globals[id.index()];
        let image_bound = !lld && [&b"_end"[..], b"_edata", b"__bss_start"].contains(&global.name());
        if matches!(global.def, Definition::LinkerDefined) && !image_bound {
            global.def = Definition::WeakUndef;
        }
        if allow_multiple || object.symbols[symbol].binding() == bald_elf_types::STB_WEAK {
            continue;
        }
        let previous = if let Definition::Section(kept) = global.def
            && global.rank == RANK_STRONG
        {
            Some((kept.file.index(), kept.sym.index()))
        } else {
            first.insert(id, (file, symbol))
        };
        if let Some((other, definition)) = previous {
            let name = shown(global.name());
            let message = format!("duplicate symbol: {name}\n{}\n{}", place(other, definition), place(file, symbol));
            errors.push(ResolveError::new(ResolveErrorKind::Duplicate, message));
        }
    }
}
