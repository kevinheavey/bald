pub mod wasm;

/// Visit names in each directory before proceeding to the next. The caller
/// supplies the filesystem lookup so detection and linking use identical order.
pub fn find<D: Copy, T>(
    directories: impl IntoIterator<Item = D>,
    name: &str,
    static_only: bool,
    mut lookup: impl FnMut(D, &str) -> Option<T>,
) -> Option<T> {
    if let Some(exact) = name.strip_prefix(':') {
        return directories.into_iter().find_map(|dir| lookup(dir, exact));
    }
    let archive = ["lib", name, ".a"].concat();
    let shared = (!static_only).then(|| ["lib", name, ".so"].concat());
    directories
        .into_iter()
        .find_map(|dir| shared.as_deref().and_then(|so| lookup(dir, so)).or_else(|| lookup(dir, &archive)))
}
