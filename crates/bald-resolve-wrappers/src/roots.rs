//! Forced real-name aliases retain their literal binding until wrapping is captured.
use bald_elf_types::STB_WEAK;
use bald_input_name::NameHashKeys;
use bald_resolve_types::{Global, NameIndex, RANK_STRONG, RANK_WEAK, lookup_gidx};
use bald_script_name::Name;
use rustc_hash::{FxHashMap, FxHashSet};

/// The wrapped name that a root reaches past the wrapper.
fn original<'a>(root: &'a Name, wrapped: &FxHashSet<&[u8]>) -> Option<&'a [u8]> {
    root.strip_prefix(b"__real_").filter(|name| wrapped.contains(*name))
}

/// Normalize only real aliases. `-u X` must not strengthen a resolved weak X.
/// Calling after `intern` preserves the original weak binding of __wrap_X.
pub fn real(
    shards: &NameIndex<'_>,
    keys: &NameHashKeys,
    globals: &mut [Global<'_>],
    files: &[bald_input_types::FileRef<'_>],
    roots: &[Name],
    wrap: &[String],
) -> Option<Vec<Name>> {
    if wrap.is_empty() || !roots.iter().any(|root| root.as_bytes().starts_with(b"__real_")) {
        return None;
    }
    let wrapped: FxHashSet<&[u8]> = wrap.iter().map(String::as_bytes).collect();
    if !roots.iter().any(|root| original(root, &wrapped).is_some()) {
        return None;
    }
    let forced: FxHashSet<&[u8]> = roots.iter().map(Name::as_bytes).collect();
    // Whether the inputs refer to each wrapped name weakly and strongly.
    let references = std::cell::OnceCell::<FxHashMap<&[u8], (bool, bool)>>::new();
    let references = || {
        references.get_or_init(|| {
            let mut found = FxHashMap::default();
            for file in files {
                for symbol in file.symbols[file.first_global..].iter().filter(|symbol| symbol.is_undef()) {
                    let name = file.sym_name(symbol);
                    if wrapped.contains(name) {
                        let (weak, strong) = found.entry(name).or_insert((false, false));
                        *(if symbol.binding() == STB_WEAK { weak } else { strong }) = true;
                    }
                }
            }
            found
        })
    };
    Some(
        roots
            .iter()
            .filter_map(|root| {
                let Some(name) = original(root, &wrapped) else {
                    return Some(root.clone());
                };
                if let Some(id) = lookup_gidx(shards, keys, name) {
                    if globals[id.index()].rank == RANK_WEAK {
                        globals[id.index()].rank = RANK_STRONG;
                    }
                    return Some(name.into());
                }
                let (weak, strong) = references().get(name).copied().unwrap_or_default();
                if strong || forced.contains(name) {
                    return Some(name.into());
                }
                (!weak).then(|| root.clone())
            })
            .collect(),
    )
}
