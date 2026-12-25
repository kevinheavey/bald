//! Long names that GNU ld takes with one dash or two, and letters that are short for one.

/// The spelling that the other tables have, mostly with two dashes. Names where GNU ld
/// reads the first letter as a short option are left out.
pub fn double(arg: &str) -> Option<&'static str> {
    // Aeneas needs 9 GB for one table with all the names.
    if let Some(long) = first(arg) {
        return Some(long);
    }
    if let Some(long) = negative(arg) {
        return Some(long);
    }
    if let Some(long) = last(arg) {
        return Some(long);
    }
    if let Some(long) = valued(arg) {
        return Some(long);
    }
    if let Some(short) = single(arg) {
        return Some(short);
    }
    directory(arg)
}

/// The tables have these names with one dash.
fn single(arg: &str) -> Option<&'static str> {
    Some(match arg {
        "--Bdynamic" => "-Bdynamic",
        "--Bgroup" => "-Bgroup",
        "--Bno-symbolic" => "-Bno-symbolic",
        "--Bshareable" => "-Bshareable",
        "--Bstatic" => "-Bstatic",
        "--Bsymbolic" => "-Bsymbolic",
        "--Bsymbolic-functions" => "-Bsymbolic-functions",
        "--EL" => "-EL",
        "--Qy" => "-Qy",
        "--Ttext-segment" => "-Ttext-segment",
        "--call_shared" => "-call_shared",
        "--dn" => "-dn",
        "--dy" => "-dy",
        "--flto" => "-flto",
        "--non_shared" => "-non_shared",
        "--nostdlib" => "-nostdlib",
        "--pie" => "-pie",
        "--plugin" => "-plugin",
        _ => return None,
    })
}

/// These read the symbols of a file, or else name a directory. The caller
/// leaves the names of files to the other handlers.
fn directory(arg: &str) -> Option<&'static str> {
    match arg {
        "-R" | "-just-symbols" | "--just-symbols" => Some("--rpath"),
        _ => None,
    }
}

/// Flags up to `m`.
fn first(arg: &str) -> Option<&'static str> {
    Some(match arg {
        "-accept-unknown-input-arch" => "--accept-unknown-input-arch",
        "-add-needed" => "--add-needed",
        "-allow-multiple-definition" => "--allow-multiple-definition",
        "-allow-shlib-undefined" => "--allow-shlib-undefined",
        "-as-needed" => "--as-needed",
        "-build-id" => "--build-id",
        "-check-sections" => "--check-sections",
        "-check-uleb128" => "--check-uleb128",
        "-copy-dt-needed-entries" => "--copy-dt-needed-entries",
        "-cref" => "--cref",
        "-ctf-variables" => "--ctf-variables",
        "-ctors-in-init-array" => "--ctors-in-init-array",
        "-debug-names" => "--debug-names",
        "-demangle" => "--demangle",
        "-detach" => "--detach",
        "-disable-linker-version" => "--disable-linker-version",
        "-disable-multiple-abs-defs" => "--disable-multiple-abs-defs",
        "-disable-new-dtags" => "--disable-new-dtags",
        "-discard-none" => "--discard-none",
        "-dynamic-list-cpp-new" => "--dynamic-list-cpp-new",
        "-dynamic-list-cpp-typeinfo" => "--dynamic-list-cpp-typeinfo",
        "-dynamic-list-data" => "--dynamic-list-data",
        "-eh-frame-hdr" => "--eh-frame-hdr",
        "-emit-relocs" => "--emit-relocs",
        "-enable-new-dtags" => "--enable-new-dtags",
        "-end-group" => "--end-group",
        "-end-lib" => "--end-lib",
        "-error-execstack" => "--error-execstack",
        "-error-rwx-segments" => "--error-rwx-segments",
        "-error-unresolved-symbols" => "--error-unresolved-symbols",
        "-fat-lto-objects" => "--fat-lto-objects",
        "-fatal-warnings" => "--fatal-warnings",
        "-force-exe-suffix" => "--force-exe-suffix",
        "-fork" => "--fork",
        "-fortran-common" => "--fortran-common",
        "-gc-keep-exported" => "--gc-keep-exported",
        "-gc-sections" => "--gc-sections",
        "-gdb-index" => "--gdb-index",
        "-gnu-unique" => "--gnu-unique",
        "-ignore-data-address-equality" => "--ignore-data-address-equality",
        "-ignore-function-address-equality" => "--ignore-function-address-equality",
        "-keep-files-mapped" => "--keep-files-mapped",
        "-keep-memory" => "--keep-memory",
        "-mmap-output-file" => "--mmap-output-file",
        _ => return None,
    })
}

/// Flags that start with `no-`.
fn negative(arg: &str) -> Option<&'static str> {
    Some(match arg {
        "-no-accept-unknown-input-arch" => "--no-accept-unknown-input-arch",
        "-no-add-needed" => "--no-add-needed",
        "-no-allow-multiple-definition" => "--no-allow-multiple-definition",
        "-no-allow-shlib-undefined" => "--no-allow-shlib-undefined",
        "-no-android-memtag-note" => "--no-android-memtag-note",
        "-no-apply-dynamic-relocs" => "--no-apply-dynamic-relocs",
        "-no-as-needed" => "--no-as-needed",
        "-no-bp-compression-sort-startup-functions" => "--no-bp-compression-sort-startup-functions",
        "-no-build-id" => "--no-build-id",
        "-no-call-graph-profile-sort" => "--no-call-graph-profile-sort",
        "-no-check-sections" => "--no-check-sections",
        "-no-check-uleb128" => "--no-check-uleb128",
        "-no-color-diagnostics" => "--no-color-diagnostics",
        "-no-copy-dt-needed-entries" => "--no-copy-dt-needed-entries",
        "-no-cref" => "--no-cref",
        "-no-ctf-variables" => "--no-ctf-variables",
        "-no-debug-names" => "--no-debug-names",
        "-no-demangle" => "--no-demangle",
        "-no-dependent-libraries" => "--no-dependent-libraries",
        "-no-detach" => "--no-detach",
        "-no-detect-odr-violations" => "--no-detect-odr-violations",
        "-no-dynamic-linker" => "--no-dynamic-linker",
        "-no-eh-frame-hdr" => "--no-eh-frame-hdr",
        "-no-enum-size-warning" => "--no-enum-size-warning",
        "-no-error-execstack" => "--no-error-execstack",
        "-no-error-rwx-segments" => "--no-error-rwx-segments",
        "-no-execute-only" => "--no-execute-only",
        "-no-export-dynamic" => "--no-export-dynamic",
        "-no-fat-lto-objects" => "--no-fat-lto-objects",
        "-no-fatal-warnings" => "--no-fatal-warnings",
        "-no-fortran-common" => "--no-fortran-common",
        "-no-gc-sections" => "--no-gc-sections",
        "-no-gdb-index" => "--no-gdb-index",
        "-no-gnu-unique" => "--no-gnu-unique",
        "-no-icf" => "--no-icf",
        "-no-incremental" => "--no-incremental",
        "-no-keep-files-mapped" => "--no-keep-files-mapped",
        "-no-keep-memory" => "--no-keep-memory",
        "-no-ld-generated-unwind-info" => "--no-ld-generated-unwind-info",
        "-no-map-whole-files" => "--no-map-whole-files",
        "-no-mmap-output-file" => "--no-mmap-output-file",
        "-no-nmagic" => "--no-nmagic",
        "-no-posix-fallocate" => "--no-posix-fallocate",
        "-no-print-gc-sections" => "--no-print-gc-sections",
        "-no-print-icf-sections" => "--no-print-icf-sections",
        "-no-print-map-discarded" => "--no-print-map-discarded",
        "-no-print-map-locals" => "--no-print-map-locals",
        "-no-quick-exit" => "--no-quick-exit",
        "-no-relax" => "--no-relax",
        "-no-rosegment" => "--no-rosegment",
        "-no-strip-discarded" => "--no-strip-discarded",
        "-no-text-reorder" => "--no-text-reorder",
        "-no-threads" => "--no-threads",
        "-no-undefined-version" => "--no-undefined-version",
        "-no-warn-backrefs" => "--no-warn-backrefs",
        "-no-warn-common" => "--no-warn-common",
        "-no-warn-constructors" => "--no-warn-constructors",
        "-no-warn-drop-version" => "--no-warn-drop-version",
        "-no-warn-execstack" => "--no-warn-execstack",
        "-no-warn-ifunc-textrel" => "--no-warn-ifunc-textrel",
        "-no-warn-mismatch" => "--no-warn-mismatch",
        "-no-warn-rwx-segments" => "--no-warn-rwx-segments",
        "-no-warn-search-mismatch" => "--no-warn-search-mismatch",
        "-no-warn-shared-textrel" => "--no-warn-shared-textrel",
        "-no-warn-symbol-ordering" => "--no-warn-symbol-ordering",
        "-no-warn-textrel" => "--no-warn-textrel",
        "-no-warnings" => "--no-warnings",
        "-no-wchar-size-warning" => "--no-wchar-size-warning",
        "-no-whole-archive" => "--no-whole-archive",
        "-no-xosegment" => "--no-xosegment",
        _ => return None,
    })
}

/// Flags from `p`.
fn last(arg: &str) -> Option<&'static str> {
    Some(match arg {
        "-package-metadata" => "--package-metadata",
        "-pic-executable" => "--pic-executable",
        "-pop-state" => "--pop-state",
        "-posix-fallocate" => "--posix-fallocate",
        "-preread-archive-symbols" => "--preread-archive-symbols",
        "-print-gc-sections" => "--print-gc-sections",
        "-print-icf-sections" => "--print-icf-sections",
        "-print-map" => "--print-map",
        "-print-memory-usage" => "--print-memory-usage",
        "-push-state" => "--push-state",
        "-quick-exit" => "--quick-exit",
        "-reduce-memory-overheads" => "--reduce-memory-overheads",
        "-relax" => "--relax",
        "-relocatable" => "--relocatable",
        "-rosegment" => "--rosegment",
        "-secure-plt" => "--secure-plt",
        "-sort-common" => "--sort-common",
        "-sort_common" => "--sort_common",
        "-start-group" => "--start-group",
        "-start-lib" => "--start-lib",
        "-stats" => "--stats",
        "-strip-all" => "--strip-all",
        "-strip-debug" => "--strip-debug",
        "-strip-discarded" => "--strip-discarded",
        "-strip-lto-sections" => "--strip-lto-sections",
        "-text-reorder" => "--text-reorder",
        "-trace" => "--trace",
        "-traditional-format" => "--traditional-format",
        "-verbose" => "--verbose",
        "-verbose-bp-section-orderer" => "--verbose-bp-section-orderer",
        "-vs-diagnostics" => "--vs-diagnostics",
        "-warn-alternate-em" => "--warn-alternate-em",
        "-warn-backrefs" => "--warn-backrefs",
        "-warn-common" => "--warn-common",
        "-warn-constructors" => "--warn-constructors",
        "-warn-drop-version" => "--warn-drop-version",
        "-warn-execstack" => "--warn-execstack",
        "-warn-execstack-objects" => "--warn-execstack-objects",
        "-warn-ifunc-textrel" => "--warn-ifunc-textrel",
        "-warn-multiple-gp" => "--warn-multiple-gp",
        "-warn-once" => "--warn-once",
        "-warn-rwx-segments" => "--warn-rwx-segments",
        "-warn-search-mismatch" => "--warn-search-mismatch",
        "-warn-section-align" => "--warn-section-align",
        "-warn-shared-textrel" => "--warn-shared-textrel",
        "-warn-symbol-ordering" => "--warn-symbol-ordering",
        "-warn-textrel" => "--warn-textrel",
        "-warn-unresolved-symbols" => "--warn-unresolved-symbols",
        "-whole-archive" => "--whole-archive",
        "-xosegment" => "--xosegment",
        _ => return None,
    })
}

/// Options with a value.
fn valued(arg: &str) -> Option<&'static str> {
    Some(match arg {
        "-b" => "--format",
        "-F" => "--filter",
        "-G" => "--gpsize",
        "-audit" => "--audit",
        "-auxiliary" => "--auxiliary",
        "-compress-debug-sections" => "--compress-debug-sections",
        "-defsym" => "--defsym",
        "-depaudit" => "--depaudit",
        "-dependency-file" => "--dependency-file",
        "-dynamic-list" => "--dynamic-list",
        "-entry" => "--entry",
        "-exclude-libs" => "--exclude-libs",
        "-filter" => "--filter",
        "-flto-partition" => "--flto-partition",
        "-gpsize" => "--gpsize",
        "-hash-size" => "--hash-size",
        "-hash-style" => "--hash-style",
        "-icf" => "--icf",
        "-ignore-unresolved-symbol" => "--ignore-unresolved-symbol",
        "-image-base" => "--image-base",
        "-keep-unique" => "--keep-unique",
        "-orphan-handling" => "--orphan-handling",
        "-pack-dyn-relocs" => "--pack-dyn-relocs",
        "-require-defined" => "--require-defined",
        "-sort-section" => "--sort-section",
        "-sysroot" => "--sysroot",
        "-trace-symbol" => "--trace-symbol",
        "-undefined" => "--undefined",
        "-unresolved-symbols" => "--unresolved-symbols",
        "-version-script" => "--version-script",
        "-wrap" => "--wrap",
        _ => return None,
    })
}
