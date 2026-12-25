//! Short options with their value in the same word.

/// The short option that starts a longer word, unless this is a long name.
pub(crate) fn short(arg: &str) -> Option<&'static str> {
    if arg.len() < 3 {
        None
    } else if arg.starts_with("-L") {
        Some("-L")
    } else if arg.starts_with("-l") {
        // The other handlers read these as long names, unlike GNU ld.
        let long = arg.starts_with("-library") || arg.starts_with("-lto-O") || arg.starts_with("-large-address-aware");
        if long { None } else { Some("-l") }
    } else if arg.starts_with("-m") {
        Some("-m")
    } else if arg.starts_with("-z") {
        Some("-z")
    } else if arg.starts_with("-y") {
        Some("-y")
    } else if arg.starts_with("-P") {
        Some("-P")
    } else if arg.starts_with("-F") {
        Some("-F")
    } else if arg.starts_with("-R") {
        Some("-R")
    } else if arg.starts_with("-I") {
        Some("-I")
    } else if longer(arg) || arg.contains('=') {
        None
    } else if arg.starts_with("-e") {
        Some("-e")
    } else if arg.starts_with("-u") {
        Some("-u")
    } else {
        None
    }
}

/// GNU ld completes such a word to a name: `-eh` is `--eh-frame-hdr`.
fn longer(arg: &str) -> bool {
    // Other linkers and ports of GNU ld have these names.
    let foreign = matches!(
        arg,
        "-emit-stub-syms"
            | "-enable-extra-pe-debug"
            | "-error-limit"
            | "-execute-only"
            | "-undefined-glob"
            | "-use-android-relr-tags"
            | "-use-blx"
    );
    foreign
        || "-eh-frame-hdr".starts_with(arg)
        || "-embedded-relocs".starts_with(arg)
        || "-emit-relocs".starts_with(arg)
        || "-enable-linker-version".starts_with(arg)
        || "-enable-new-dtags".starts_with(arg)
        || "-enable-non-contiguous-regions-warnings".starts_with(arg)
        || "-end-group".starts_with(arg)
        || "-entry".starts_with(arg)
        || "-error-execstack".starts_with(arg)
        || "-error-handling-script".starts_with(arg)
        || "-error-rwx-segments".starts_with(arg)
        || "-error-unresolved-symbols".starts_with(arg)
        || "-exclude-libs".starts_with(arg)
        || "-export-dynamic-symbol-list".starts_with(arg)
        || "-undefined-version".starts_with(arg)
        || "-unique".starts_with(arg)
        || "-unresolved-symbols".starts_with(arg)
}
