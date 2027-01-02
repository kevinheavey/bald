//! LLD's defined-symbol wrapping creates the wrapper reference before binding.
pub mod roots;
use bald_elf_types::STB_WEAK;
use bald_input_types::{FileId, FileRef, GlobalId};
use bald_resolve_types::{Definition, Global, NameIndex, RANK_WEAK, StrongReference, intern_extra, lookup_gidx};
use rustc_hash::FxHashMap;

/// `common_file` finds an object with COMMON storage of strong binding for a
/// global. Only a wrapped COMMON without a strong reference asks for it.
pub fn intern<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    keys: &bald_input_name::NameHashKeys,
    shards: &mut NameIndex<'_>,
    globals: &mut Vec<Global<'link>>,
    wrap: &[String],
    strong_ir: &[Vec<u8>],
    common_file: impl Fn(GlobalId) -> Option<FileId>,
) {
    let strong_ir: rustc_hash::FxHashSet<&[u8]> = strong_ir.iter().map(Vec::as_slice).collect();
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
                Definition::Common { .. } => {
                    global.strong_reference().or_else(|| common_file(real).map(StrongReference::File))
                }
                Definition::LinkerDefined | Definition::Absolute { .. } | Definition::DiscardedCommon { .. } => {
                    global.strong_reference()
                }
            };
            // LLD transfers the resolved original binding, even when a strong
            // reference selected a weak definition. Direct wrapper demands stay.
            // ThinLTO may weaken a strong IR definition. Wrapping preceded
            // codegen, so retain its original demand without changing the
            // generated definition's binding.
            let preserved = strong_ir.contains(name.as_bytes());
            let reference = if global.rank == RANK_WEAK && !preserved { None } else { reference };
            let name = arena.aligned_copy(format!("__wrap_{name}").as_bytes());
            let wrapper = intern_extra(shards, globals, keys, name);
            let merged = globals[wrapper.index()].strong_ref().or(reference);
            globals[wrapper.index()].set_strong_ref(merged);
        }
    });
}

/// Finds the first object with COMMON storage of strong binding for a global.
pub fn strong_commons<'a>(
    files: &'a [FileRef<'_>],
    file_globals: &'a [&mut [GlobalId]],
) -> impl Fn(GlobalId) -> Option<FileId> + 'a {
    let owners = std::cell::OnceCell::<FxHashMap<GlobalId, FileId>>::new();
    move |global| {
        let owners = owners.get_or_init(|| {
            let mut owners = FxHashMap::default();
            for (index, (file, slots)) in files.iter().zip(file_globals).enumerate() {
                let symbols = &file.symbols[file.first_global.min(file.symbols.len())..];
                for (symbol, &slot) in symbols.iter().zip(slots.iter()) {
                    if symbol.is_common() && symbol.binding() != STB_WEAK {
                        owners.entry(slot).or_insert(FileId::from_usize_unchecked(index));
                    }
                }
            }
            owners
        });
        owners.get(&global).copied()
    }
}

#[cfg(test)]
mod tests;
