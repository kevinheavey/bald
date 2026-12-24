use bald_resolve_types::WrapRenames;
use rustc_hash::FxHashMap;

/// Build the undefined-reference renames implied by --wrap. Both archive
/// extraction and final resolution must use this exact mapping.
pub fn build_wrap_rename<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    wrap: &[String],
) -> WrapRenames<'link> {
    build_wrap_rename_mode(storage, wrap, false)
}

pub fn build_wrap_rename_mode<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    wrap: &[String],
    lld: bool,
) -> WrapRenames<'link> {
    let mut rename = FxHashMap::default();
    for w in wrap {
        let orig: &'link [u8] = storage.retain(w.clone().into_bytes());
        let wrapped: &'link [u8] = storage.retain(format!("__wrap_{w}").into_bytes());
        let real: &'link [u8] = storage.retain(format!("__real_{w}").into_bytes());
        rename.insert(orig, wrapped);
        if lld {
            rename.insert(real, orig);
        } else {
            rename.entry(real).or_insert(orig);
        }
    }
    WrapRenames::new(rename)
}

/// LLD goes through the `--wrap` options in order and passes over a name that it does not know. The names
/// `__wrap_foo` and `__real_foo` are known after `--wrap=foo`, also if no input has them.
pub fn retain_known(wrap: &mut Vec<String>, mut mentioned: impl FnMut(&[u8]) -> bool) {
    let mut made = rustc_hash::FxHashSet::default();
    wrap.retain(|name| {
        let known = made.contains(name) || mentioned(name.as_bytes());
        if known {
            made.extend(["__wrap_", "__real_"].map(|prefix| format!("{prefix}{name}")));
        }
        known
    });
}
