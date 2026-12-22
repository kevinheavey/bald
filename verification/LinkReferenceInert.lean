/-! Options that cannot change what the linked program does, named
without their leading dashes. The [option list](../clanker-docs/link-options.md)
gives the reason for each. -/
namespace LinkReference.Command

/-- Accepted without a value. -/
def inert : List String := [
   -- The output format, and layout defaults which hold in any case.
   "no-pie-warning", "no-stats", "EL", "check-sections", "no-check-sections", "no-omagic", "no-nmagic",
   "no-rosegment", "rosegment", "xosegment", "no-xosegment", "no-strip-discarded", "strip-discarded",
   "ctors-in-init-array", "text-reorder", "no-text-reorder", "no-copy-dt-needed-entries", "no-add-needed",
   "no-ld-generated-unwind-info", "ld-generated-unwind-info", "disable-linker-version", "no-gdb-index",
   "no-debug-names", "no-android-memtag-note", "no-apply-dynamic-relocs", "no-execute-only", "incremental",
   "no-incremental", "sort_common", "sort-common", "traditional-format", "force-exe-suffix", "Qy",
   "gc-keep-exported", "no-dependent-libraries", "ignore-function-address-equality",
   "ignore-data-address-equality", "gdb-index",
   "debug-names",
   -- Checks and messages. Problems in the input are errors here in any case.
   "no-warnings", "w", "no-warn-mismatch", "no-warn-search-mismatch", "warn-search-mismatch", "warn-execstack",
   "no-warn-execstack", "warn-execstack-objects", "no-error-execstack", "warn-rwx-segments",
   "no-warn-rwx-segments", "no-error-rwx-segments", "warn-common", "no-warn-common", "warn-once",
   "warn-constructors", "no-warn-constructors", "warn-multiple-gp", "warn-alternate-em", "warn-section-align",
   "warn-shared-textrel", "no-warn-shared-textrel", "warn-textrel", "no-warn-textrel", "warn-ifunc-textrel",
   "no-warn-ifunc-textrel", "warn-backrefs", "no-warn-backrefs", "warn-symbol-ordering",
   "no-warn-symbol-ordering", "warn-drop-version", "no-warn-drop-version", "no-enum-size-warning",
   "no-wchar-size-warning", "check-dynamic-relocations", "no-check-dynamic-relocations",
   "detect-odr-violations", "no-detect-odr-violations", "accept-unknown-input-arch",
   "no-accept-unknown-input-arch", "disable-multiple-abs-defs", "check-uleb128", "no-check-uleb128",
   "demangle", "no-demangle", "color-diagnostics", "no-color-diagnostics", "vs-diagnostics", "no-cref",
   "no-print-gc-sections", "no-print-map-discarded", "no-print-map-locals", "stats", "perf", "verbose", "V", "g",
   "enable-non-contiguous-regions-warnings",
   -- How the linker runs.
   "threads", "no-threads", "fork", "no-fork", "detach", "no-detach", "quick-exit", "no-quick-exit",
   "full-shutdown", "map-whole-files", "no-map-whole-files", "keep-files-mapped", "no-keep-files-mapped",
   "keep-memory", "no-keep-memory", "reduce-memory-overheads", "mmap-output-file", "no-mmap-output-file",
   "posix-fallocate", "no-posix-fallocate", "preread-archive-symbols",
   -- Order of sections for speed.
   "call-graph-profile-sort", "no-call-graph-profile-sort", "bp-compression-sort-startup-functions",
   "no-bp-compression-sort-startup-functions", "verbose-bp-section-orderer",
   -- Code generation. Inputs which still need it are rejected.
   "flto", "plugin-save-temps", "save-temps", "disable-verify", "lto-CGO2", "lto-O2", "lto-debug-pass-manager",
   "no-lto-", "lto-pgo-warn-mismatch", "no-lto-pgo-warn-mismatch", "lto-whole-program-visibility",
   "no-lto-whole-program-visibility", "lto-validate-all-vtables-have-type-infos",
   "no-lto-validate-all-vtables-have-type-infos", "lto-unique-basic-block-section-names",
   "no-lto-unique-basic-block-section-names", "lto-basic-block-address-map", "no-lto-basic-block-address-map",
   "lto-cs-profile-generate", "opt-remarks-with-hotness", "no-fat-lto-objects", "fat-lto-objects",
   "strip-lto-sections", "ctf-variables", "no-ctf-variables"]

/-- Accepted with a value. Libraries behind the shared inputs are not
searched, so -rpath-link has nothing to do. -/
def inertValue : List String := [
   "plugin", "plugin-opt", "rpath-link", "hash-size", "hash-bucket-empty-fraction", "max-cache-size",
   "thread-count", "thread-count-initial", "thread-count-middle", "thread-count-final", "read-workers",
   "spare-dynamic-tags", "flto-partition", "mllvm", "lto", "lto-O", "lto-CGO", "lto-partitions",
   "lto-aa-pipeline", "lto-newpm-passes", "lto-sample-profile", "lto-cs-profile-file", "cs-profile-path",
   "lto-obj-path", "lto-basic-block-sections", "lto-known-safe-vtables", "lto-library", "lto-adapter",
   "load-pass-plugin", "opt-remarks-filename", "opt-remarks-format", "opt-remarks-passes",
   "opt-remarks-hotness-threshold", "thinlto-cache-dir", "thinlto-cache-policy", "thinlto-jobs",
   "thinlto-distributor", "thinlto-distributor-arg", "thinlto-remote-compiler", "thinlto-remote-compiler-arg",
   "thinlto-remote-compiler-prepend-arg", "thinlto-single-module", "ctf-share-types", "symbol-ordering-file",
   "call-graph-ordering-file", "irpgo-profile", "bp-startup-sort", "bp-compression-sort",
   "bp-compression-sort-section", "warn-backrefs-exclude", "error-limit", "build-id-chunk-size-for-treehash",
   "build-id-min-file-size-for-treehash", "icf-iterations", "gpsize", "cache"]

/-- Keywords of -z. The PLT is always separate, starts with endbr64 and
lies in its own code pages. Text relocations are never made. -/
def inertKeywords := ["separate-code", "noseparate-code", "separate-loadable-segments", "ibtplt", "text", "notext", "textoff",
   "combreloc", "nocombreloc", "copyreloc", "rela", "sectionheader", "keep-text-section-prefix",
   "nokeep-text-section-prefix", "nomark-plt", "norewrite-endbr", "nounique-symbol", "report-relative-reloc",
   "noextern-protected-data", "nostart-stop-gc", "nomemory-seal", "start-stop-visibility=hidden"]

def inertKeywordValues := ["common-page-size","cet-report","lam-report","lam-u48-report","lam-u57-report"]

end LinkReference.Command
