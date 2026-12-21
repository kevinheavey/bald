//! Separate operands accepted by the WebAssembly driver's early control scans.
pub fn separate_value(arg: &str) -> bool {
    let Some(first) = arg.strip_prefix('-') else { return false };
    let name = first.strip_prefix('-').unwrap_or(first);
    matches!(
        name,
        "Map"
            | "entry"
            | "mllvm"
            | "rpath"
            | "rsp-quoting"
            | "threads"
            | "trace-symbol"
            | "undefined"
            | "unresolved-symbols"
            | "wrap"
            | "allow-undefined-file"
            | "export"
            | "export-if-defined"
            | "keep-section"
            | "soname"
            | "features"
            | "library"
            | "library-path"
    ) || matches!(
        arg,
        "-o" | "-O"
            | "-e"
            | "-u"
            | "-m"
            | "-L"
            | "-l"
            | "-z"
            | "-y"
            | "--output"
            | "--reproduce"
            | "--dependency-file"
            | "-dependency-file"
            | "--lto-O"
            | "--lto-CGO"
            | "--lto-adapter"
            | "--cache"
            | "--lto-partitions"
            | "--thinlto-cache-policy"
            | "--thinlto-prefix-replace"
            | "--thinlto-object-suffix-replace"
            | "--lto-obj-path"
            | "--lto-library"
            | "--lto-backend"
            | "--thinlto-cache-dir"
            | "--global-base"
            | "--error-limit"
    )
}
