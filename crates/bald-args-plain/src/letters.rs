//! Short options with their value in the same word.

/// The short option that starts a longer word, unless this is a long name.
pub(crate) fn short(arg: &str) -> Option<&'static str> {
    if arg.len() < 3 {
        None
    } else if arg.starts_with("-L") {
        Some("-L")
    } else if arg.starts_with("-l") {
        // GNU ld reads -l ibrary, which nobody means. The other handlers refuse it.
        if matches!(name(arg), "-library" | "-library-path" | "-large-address-aware") { None } else { Some("-l") }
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
    } else {
        let letter = completed(arg)?;
        if longer(name(arg)) { None } else { Some(letter) }
    }
}

/// The word without a value after `=`.
fn name(arg: &str) -> &str {
    match arg.split_once('=') {
        Some((name, _)) => name,
        None => arg,
    }
}

/// The other letters. GNU ld has long names that start with them.
fn completed(arg: &str) -> Option<&'static str> {
    if arg.starts_with("-e") {
        Some("-e")
    } else if arg.starts_with("-u") {
        Some("-u")
    } else if arg.starts_with("-o") {
        Some("-o")
    } else if arg.starts_with("-h") {
        Some("-h")
    } else if arg.starts_with("-f") {
        Some("-f")
    } else if arg.starts_with("-A") {
        Some("-A")
    } else if arg.starts_with("-b") {
        Some("-b")
    } else if arg.starts_with("-G") {
        Some("-G")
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
            | "-end-lib"
            | "-error-limit"
            | "-execute-only"
            | "-extend-branches"
            | "-undefined-glob"
            | "-use-android-relr-tags"
            | "-use-blx"
            | "-optimize-bb-jumps"
            | "-opt-remarks-"
            | "-opt-remarks-filename"
            | "-opt-remarks-format"
            | "-opt-remarks-hotness-threshold"
            | "-opt-remarks-passes"
            | "-opt-remarks-with-hotness"
            | "-hash-bucket-empty-fraction"
            | "-help-all"
            | "-help-hidden"
            | "-fat-lto-objects"
            | "-filler"
            | "-fix-arm1176"
            | "-fix-cortex-a8"
            | "-fix-stm32l4xx-629360"
            | "-fix-v4bx"
            | "-fix-v4bx-interworking"
            | "-flavor"
            | "-forceinteg"
            | "-fork"
            | "-fortran-common"
            | "-full-shutdown"
            | "-base_file"
            | "-basic-block-sections"
            | "-be32"
            | "-be8"
            | "-bp-compression-sort"
            | "-bp-compression-sort-section"
            | "-bp-compression-sort-startup-functions"
            | "-bp-startup-sort"
            | "-branch-to-branch"
            | "-bss-plt"
            | "-build-id-chunk-size-for-treehash"
            | "-build-id-min-file-size-for-treehash"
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
        || "-orphan-handling".starts_with(arg)
        || "-out-implib".starts_with(arg)
        || "-hash-size".starts_with(arg)
        || "-hash-style".starts_with(arg)
        || "-help".starts_with(arg)
        || "-fatal-warnings".starts_with(arg)
        || "-filter".starts_with(arg)
        || "-fini".starts_with(arg)
        || "-fix-cortex-a53-835769".starts_with(arg)
        || "-fix-cortex-a53-843419".starts_with(arg)
        || "-flto-partition".starts_with(arg)
        || "-force-exe-suffix".starts_with(arg)
        || "-force-group-allocation".starts_with(arg)
        || "-format".starts_with(arg)
        || "-fuse-ld".starts_with(arg)
        || "-build-id".starts_with(arg)
}
