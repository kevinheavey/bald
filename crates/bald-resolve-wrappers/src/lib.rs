//! LLD's defined-symbol wrapping creates the wrapper reference before binding.
pub mod roots;
use bald_resolve_types::{Definition, Global, NameIndex, RANK_WEAK, StrongReference, intern_extra, lookup_gidx};
pub fn intern<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    keys: &bald_input_name::NameHashKeys,
    shards: &mut NameIndex<'_>,
    globals: &mut Vec<Global<'link>>,
    wrap: &[String],
    strong_ir: &[Vec<u8>],
) {
    storage.with_arena(|arena| {
        for name in wrap {
            let Some(real) = lookup_gidx(shards, keys, name.as_bytes()) else {
                continue;
            };
            let global = &globals[real.index()];
            let reference = match global.def {
                Definition::Section(symbol) => global.strong_reference().or(Some(StrongReference::File(symbol.file))),
                Definition::WeakUndef | Definition::DeferredUndef | Definition::Dynamic { .. } => {
                    continue;
                }
                Definition::Common { .. }
                | Definition::LinkerDefined
                | Definition::Absolute { .. }
                | Definition::DiscardedCommon { .. } => global.strong_reference(),
            };
            // LLD transfers the resolved original binding, even when a strong
            // reference selected a weak definition. Direct wrapper demands stay.
            // ThinLTO may weaken a strong IR definition. Wrapping preceded
            // codegen, so retain its original demand without changing the
            // generated definition's binding.
            let preserved = strong_ir.iter().any(|original| original.as_slice() == name.as_bytes());
            let reference = if global.rank == RANK_WEAK && !preserved { None } else { reference };
            let name = arena.aligned_copy(format!("__wrap_{name}").as_bytes());
            let wrapper = intern_extra(shards, globals, keys, name);
            let merged = globals[wrapper.index()].strong_ref().or(reference);
            globals[wrapper.index()].set_strong_ref(merged);
        }
    });
}

#[cfg(test)]
mod tests;

/// ld.lld's --wrap also sends a file's references through its own defined
/// `foo` to `__wrap_foo` (GNU ld renames only undefined references, as
/// phase 1 did), while `__real_foo` still names `foo`. Only a wrapper that
/// something defines takes them over.
pub fn redirect_wrapped_definitions(
    files: &[bald_input_types::FileRef<'_>],
    resolution: &mut bald_resolve_types::Resolution<'_>,
    wrap: &[String],
) {
    use rayon::prelude::{IntoParallelRefMutIterator, ParallelIterator};
    let renames: rustc_hash::FxHashMap<bald_input_types::GlobalId, bald_input_types::GlobalId> = (wrap.iter())
        .filter_map(|name| {
            let real = resolution.lookup_idx(name.as_bytes())?;
            let wrapper = resolution.lookup_idx(format!("__wrap_{name}").as_bytes())?;
            (real != wrapper).then_some((real, wrapper))
        })
        .collect();
    if renames.is_empty() {
        return;
    }
    let mut slots: Vec<_> = (files.iter())
        .zip(resolution.file_globals.iter_mut())
        .map(|(file, slots)| (&file.symbols[file.first_global.min(file.symbols.len())..], &mut **slots))
        .collect();
    slots.par_iter_mut().for_each(|(symbols, slots)| {
        for (symbol, slot) in symbols.iter().zip(slots.iter_mut()) {
            if !symbol.is_undef()
                && let Some(&wrapper) = renames.get(slot)
            {
                *slot = wrapper;
            }
        }
    });
}
