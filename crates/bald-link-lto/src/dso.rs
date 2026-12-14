/// GNU ld counts a shared library's reference to an IR definition only when
/// the definition is visible from outside (ld/plugin.c
/// `is_visible_from_outside`): a hidden or internal one stays IR-only, so the
/// plugin may internalize it and the library binds elsewhere. Forget those of
/// `dso_only`, the names only shared libraries referenced so far (native
/// objects record theirs later).
fn forget_hidden_dso_references<'a>(
    native: &mut NativeSymbols<'a>,
    claimed: &[ClaimedFile<'_>],
    dso_only: Vec<&'a [u8]>,
) {
    if dso_only.is_empty() {
        return;
    }
    // Merged visibility is the most constraining one: any internal or hidden
    // mention hides the name.
    let hidden: FxHashSet<&[u8]> = (claimed.iter().filter(|file| !file.probed()).flat_map(|file| &file.symbols))
        .filter(|symbol| matches!(symbol.visibility, 1 | 2))
        .map(|symbol| symbol.name.as_slice())
        .collect();
    for name in dso_only {
        if hidden.contains(name) {
            native.references.remove(name);
        }
    }
}
