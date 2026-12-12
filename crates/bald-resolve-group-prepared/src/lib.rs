//! Resolve immutable lazy spellings in parallel, before the serial replay
//! of group passes: each member's names, by their dense ids (`find`).
use bald_input_name::{NameHashKeys, name_confirm};
use bald_input_types::LazySym;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use rayon::prelude::*;

/// What replaying one member does to the dense name states.
#[derive(Clone)]
pub struct Actions {
    pub references: Vec<(usize, usize, bool)>,
    pub definitions: Vec<usize>,
    pub weak: Vec<usize>,
}

/// Each lazy member's actions; none for other inputs.
pub fn collect<'link, T, F, R>(
    par: &bald_par::Par,
    files: &[T],
    keys: &NameHashKeys,
    find: &F,
    rename: &R,
) -> Vec<Option<Actions>>
where
    T: ExtractionInput<'link>,
    F: Fn(u64, &[u8]) -> Option<usize> + Sync,
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
{
    par.iter(files)
        .map(|file| {
            let ExtractionView::Summary { syms, meta, lazy: true, .. } = file.extraction_view() else {
                return None;
            };
            let mut actions = Actions { references: Vec::new(), definitions: Vec::new(), weak: Vec::new() };
            for (index, symbol) in syms.iter().enumerate() {
                let (name, reference, common) = match symbol {
                    LazySym::StrongUndef(name) => (*name, true, false),
                    LazySym::Common(name) => (*name, true, true),
                    LazySym::Def(name) | LazySym::StrongDef(name) => (*name, false, false),
                    LazySym::WeakUndef(name) => (*name, false, false),
                };
                let renamed =
                    if matches!(symbol, LazySym::StrongUndef(_) | LazySym::WeakUndef(_)) { rename(name) } else { None };
                let name = renamed.unwrap_or(name);
                let hash = if renamed.is_some() {
                    name_confirm(keys, name)
                } else {
                    meta.get(index).map_or_else(|| name_confirm(keys, name), |meta| meta.c)
                };
                if let Some(id) = find(hash, name) {
                    if matches!(symbol, LazySym::WeakUndef(_)) {
                        actions.weak.push(id);
                    } else if reference {
                        actions.references.push((id, index, common));
                    } else {
                        // Dense states occupy at least one byte, so the Vec's
                        // allocation bound leaves one spare ordinal bit.
                        actions.definitions.push((id << 1) | usize::from(matches!(symbol, LazySym::Def(_))));
                    }
                }
            }
            Some(actions)
        })
        .collect()
}
