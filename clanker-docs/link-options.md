# Options of the reference linker

What the [reference linker](link-reference.md) does with each ELF option that Bald knows.
The lists describe [`LinkReferenceLinker`](link-reference.md#the-command), the
command that compilers call.
[The test](../verification/system_link_options.py) reads this file. It fails if an option
in Bald's catalogs is missing here, or if the command treats one differently.

Options can start with one or two dashes, and take a value after `=` or as the
next argument. A word such as `-eh` is an error, because GNU ld completes it to `--eh-frame-hdr` instead of reading `-e h`.
An unknown option is an error, and so is each one under
[Out of scope](#out-of-scope).

## Supported

Inputs and search: `(` `)` `start-group` `end-group` `start-lib` `end-lib` `as-needed` `no-as-needed`
`copy-dt-needed-entries` `add-needed` `whole-archive` `no-whole-archive` `push-state` `pop-state` `Bstatic` `Bdynamic` `dn` `dy` `call_shared`
`non_shared` `L` `l` `library` `library-path` `rpath-link` `nostdlib` `sysroot` `m` `format` `b` `oformat` `architecture`
`flavor` `chroot`

Kind of output: `o` `output` `shared` `Bshareable` `pie` `no-pie` `nopie` `pic-executable` `no-pic-executable`
`static` `no-dynamic-linker` `dynamic-linker` `r` `relocatable` `d` `dc` `dp` `Ur` `unique` `force-group-allocation` `e` `entry` `image-base` `Ttext-segment` `eh-frame-hdr`
`no-eh-frame-hdr` `gc-sections` `no-gc-sections` `gc-keep-exported` `sort-section` `Ttext` `Tdata` `Tbss` `section-start` `n` `nmagic` `N` `omagic` `no-nmagic` `no-omagic` `T` `script` `orphan-handling` `version` `z`

Symbols: `u` `undefined` `undefined-glob` `require-defined` `defsym` `wrap` `exclude-libs` `allow-multiple-definition`
`no-allow-multiple-definition` `no-undefined` `unresolved-symbols` `warn-unresolved-symbols`
`error-unresolved-symbols` `ignore-unresolved-symbol` `allow-shlib-undefined` `no-allow-shlib-undefined`
`fatal-warnings` `no-fatal-warnings` `w` `no-warnings` `gnu-unique` `no-gnu-unique` `version-script` `default-symver` `version-exports-section` `undefined-version`
`no-undefined-version`

Exports and binding: `E` `export-dynamic` `no-export-dynamic` `export-dynamic-symbol`
`export-dynamic-symbol-list` `dynamic-list` `dynamic-list-data` `dynamic-list-cpp-new`
`dynamic-list-cpp-typeinfo` `Bsymbolic` `Bsymbolic-functions` `Bsymbolic-non-weak`
`Bsymbolic-non-weak-functions` `Bno-symbolic` `Bgroup`

Dynamic section: `h` `soname` `rpath` `R` `just-symbols` `enable-new-dtags` `disable-new-dtags` `init` `fini` `F` `filter` `f`
`auxiliary` `audit` `depaudit` `P` `hash-style` `pack-dyn-relocs`

Checks of GNU ld: `error-execstack` `error-rwx-segments`

Output in spite of errors: `noinhibit-exec` `noinhibit_exec`

[Reports](link-output.md#reports): `t` `trace` `y` `trace-symbol` `cref` `print-archive-stats` `why-extract` `print-gc-sections` `print-memory-usage`

As in GNU ld, `-R` and `--just-symbols` with a directory, or with a name that does not exist, are like `-rpath`. With a file
they are an error here, because reading only the symbols of a file is not supported.

[Metadata](link-output.md): `s` `strip-all` `S` `strip-debug` `x` `discard-all` `X` `discard-locals`
`discard-none` `retain-symbols-file` `build-id` `no-build-id` `compress-debug-sections` `M` `print-map` `Map` `q` `emit-relocs` `icf`
`no-icf` `keep-unique` `print-icf-sections` `no-print-icf-sections` `dependency-file` `package-metadata`

For AArch64, and an error elsewhere: `fix-cortex-a53-843419` `no-fix-cortex-a53-843419`

Details that differ from GNU ld or LLD:

- `-w` allows undefined names and several definitions of a name, as in GNU ld. The other errors that GNU ld then hides, such as an
  overflow of a relocation, are still errors here.
- `--defsym` takes a number, a symbol, or a symbol plus or minus a number. Other
  expressions are an error. The target has to be defined in an object. Names have letters, digits, `_`, `.` and `$`.
- `--version-script`, `--dynamic-list` and `--export-dynamic-symbol-list` read names
  and glob patterns. [Patterns in `extern "C++"`](#patterns-for-c-names) match the C++ spelling of a name, in GNU mode.
- `-T` works for [every kind of output](system-link.md#placement-scripts). Outside of freestanding
  static executables, `--orphan-handling` needs a script.
- `-Ttext`, `-Tdata`, `-Tbss` and `--section-start` [put a section at an address](system-link.md#addresses-on-the-command-line),
  with or without a script.
- `--sort-section=name` and `--sort-section=alignment` order the input sections inside of `.text`, `.data`, `.rodata`, `.bss` and the like. Other sections keep the
  order of the inputs, as in GNU ld, since code can walk them, such as constructors or what lies between `__start_x` and `__stop_x`. The reference doesn't put code such as `.text.hot` in front, so those sections are sorted together with the rest. A script or an option that needs one,
  such as `-Ttext`, is an error with it. LLD only sorts what a script lists, so the option has no effect in its mode.
- `-n` and `-N` [leave out pages and headers](system-link.md#without-pages). `-n` keeps code and data in separate segments, unlike GNU ld.
- `--image-base` and `-Ttext-segment` only apply to an executable that cannot move
  and has no script.
- `--fatal-warnings` turns `--warn-unresolved-symbols` and the warning about `--package-metadata` into errors, unless `-w`
  hides the warning. No other warning exists. In GNU ld `-w` also writes a file in spite of undefined names.
- `--error-execstack` and `--error-rwx-segments` refuse an object that asks for an executable stack, and a segment that is writable and
  executable. As in GNU ld, `--no-error-…` after it takes it back, and so does `--no-warn-…` in any place, unless `--warn-…` follows that. With
  `-z execstack` or `-z noexecstack` the objects have no say. LLD has neither option, so with `--flavor ld.lld` both are errors. The
  warnings themselves are not printed, so `--fatal-warnings` does not refuse these files.
- `-d`, `-dc` and `-dp` [give COMMON symbols storage](link-output.md#relocatable-output) with `-r`, and change nothing in a final link.
  LLD ignores `-d` and has no other spelling. GNU ld has no `--define-common`, so it stays an error.
- `--unique` and `--unique=PATTERN` [keep sections apart](link-output.md#relocatable-output) with `-r`, and are errors in a final link.
  `--force-group-allocation` changes nothing there. `-Ur` is `-r`, as in GNU ld for ELF. LLD has neither `-Ur` nor patterns.
- After `--copy-dt-needed-entries` or `--add-needed`, a library that the program needs also offers the libraries behind it, as if they came
  last after `--as-needed`. This counts for the libraries up to `--no-copy-dt-needed-entries`. LLD has neither. If a library before the option already
  needs the same library, GNU ld doesn't offer it, contrary to its manual. Bald and the reference do.
- `--retain-symbols-file` names the only symbols that `.symtab` keeps, and `-r` also keeps those that a relocation needs. Of it, `-s` and `-S`,
  the last one counts. A second one is an error, as in GNU ld. It is also an error with `--emit-relocs`, and in LLD's mode, where it hides
  names from the loader. Unlike GNU ld, neither Bald nor the reference keeps the names of source files with it.
- `--default-symver` gives every exported name without a version the `-soname` or file name as its version. LLD lacks it.
- With this option or a version script, each version gets an absolute symbol with its name and the value 0, as in GNU ld and Bald. Nothing uses it when a program runs,
  but Debian's `dh_makeshlibs` compares the symbols of a library with a list and refuses one without them. There is none if the link has a symbol of that name, which GNU ld
  and Bald refuse if an object defines it. LLD writes none.
- `--version-exports-section=VERSION` adds VERSION to the version script, with the names and patterns that sections `.exports` of the
  selected objects list. All other names become local, and these sections are left out. Of several in one object, only the first counts,
  as in GNU ld. An empty VERSION only selects the names. `-r` ignores the option. LLD lacks it. With `--default-symver` it is an error.
- `--undefined-glob=PATTERN` loads the archive members that define a matching name, as `-u` does for one name. GNU ld lacks it, but Bald
  takes it in GNU ld's mode too. In LLD's mode, `--gc-sections` can still remove what it loaded, and a library with a matching name is needed.
- `--noinhibit-exec` writes the output in spite of undefined names, which are zero, and of several definitions, of which the first counts.
  It reports each undefined name, but only the first name with several definitions. Relocations that overflow stay errors, unlike in GNU ld, LLD and Bald, and with
  `-r` the option changes nothing. In LLD's mode, `--fatal-warnings` undoes it. Only GNU ld has the spelling `--noinhibit_exec`.
- `-r` followed by `-no-pie` is an error. GNU ld would write an executable in the form of `-N`.
- With `--unresolved-symbols=ignore-all` and similar options, the address of a missing name is zero,
  unless the loader is asked for it. The loader then has to find it.
- `--flavor ld.lld` searches archives [in LLD's order](system-link.md).
- `--package-metadata` reads its text [as GNU ld 2.44 or LLD 22 does](link-output.md#package-metadata). In GNU mode only the last text counts, so a bad
  one before it brings no warning.

## Accepted without effect

These cannot change what a program does. A few would only change its speed.

The output already has this form, or the option asks for a default: `EL` `Qy` `check-sections` `secure-plt`
`no-check-sections` `rosegment` `no-rosegment` `xosegment` `no-xosegment`
`relax` `no-relax` `strip-discarded` `no-strip-discarded` `ctors-in-init-array`
`no-copy-dt-needed-entries` `no-add-needed` `ld-generated-unwind-info` `no-ld-generated-unwind-info`
`disable-linker-version` `no-android-memtag-note`
`no-apply-dynamic-relocs` `no-execute-only` `traditional-format` `force-exe-suffix` `fortran-common`
`no-dependent-libraries` `spare-dynamic-tags` `gpsize` `G`

Indexes for a faster debugger: `gdb-index` `no-gdb-index` `debug-names` `no-debug-names` `ctf-variables`
`no-ctf-variables` `ctf-share-types`

Less folding than the option allows: `ignore-data-address-equality` `ignore-function-address-equality`
`icf-iterations`

Checks and messages of other linkers: `no-warn-mismatch` `warn-search-mismatch`
`no-warn-search-mismatch` `warn-execstack` `no-warn-execstack` `warn-execstack-objects`
`no-error-execstack` `warn-rwx-segments` `no-warn-rwx-segments` `no-error-rwx-segments` `warn-common`
`no-warn-common` `warn-once` `warn-constructors` `no-warn-constructors` `warn-multiple-gp`
`warn-alternate-em` `warn-section-align` `warn-shared-textrel` `no-warn-shared-textrel` `warn-textrel`
`no-warn-textrel` `warn-ifunc-textrel` `no-warn-ifunc-textrel` `warn-backrefs` `no-warn-backrefs`
`warn-backrefs-exclude` `warn-symbol-ordering` `no-warn-symbol-ordering` `warn-drop-version`
`no-warn-drop-version` `no-enum-size-warning` `no-wchar-size-warning` `check-dynamic-relocations`
`no-check-dynamic-relocations` `detect-odr-violations` `no-detect-odr-violations`
`accept-unknown-input-arch` `no-accept-unknown-input-arch` `disable-multiple-abs-defs` `check-uleb128`
`no-check-uleb128` `demangle` `no-demangle` `color-diagnostics` `no-color-diagnostics` `vs-diagnostics`
`error-limit` `no-cref` `no-print-gc-sections` `no-print-map-discarded` `no-print-map-locals` `stats` `perf`
`verbose` `V` `v` `enable-non-contiguous-regions-warnings`

How the linker runs: `threads` `no-threads` `thread-count` `thread-count-initial` `thread-count-middle`
`thread-count-final` `read-workers` `fork` `no-fork` `detach` `no-detach` `quick-exit` `no-quick-exit`
`full-shutdown` `map-whole-files` `no-map-whole-files` `keep-files-mapped` `no-keep-files-mapped`
`keep-memory` `no-keep-memory` `reduce-memory-overheads` `max-cache-size` `mmap-output-file`
`no-mmap-output-file` `posix-fallocate` `no-posix-fallocate` `preread-archive-symbols` `cache` `incremental`
`no-incremental` `hash-size` `hash-bucket-empty-fraction` `build-id-chunk-size-for-treehash`
`build-id-min-file-size-for-treehash` `O`

Order of code and data for speed: `sort-common` `sort_common` `text-reorder` `no-text-reorder`
`symbol-ordering-file` `call-graph-ordering-file` `call-graph-profile-sort` `no-call-graph-profile-sort`
`irpgo-profile` `bp-startup-sort` `bp-compression-sort` `bp-compression-sort-section`
`bp-compression-sort-startup-functions` `no-bp-compression-sort-startup-functions`
`verbose-bp-section-orderer`

Compiling LTO inputs, which are rejected when they are read: `g` `plugin` `plugin-opt` `plugin-save-temps`
`save-temps` `disable-verify` `mllvm` `load-pass-plugin` `flto` `flto-partition` `lto` `no-lto-` `lto-O`
`lto-O2` `lto-CGO` `lto-CGO2` `lto-partitions` `lto-aa-pipeline` `lto-newpm-passes` `lto-debug-pass-manager`
`lto-sample-profile` `lto-cs-profile-file` `lto-cs-profile-generate` `cs-profile-path`
`lto-pgo-warn-mismatch` `no-lto-pgo-warn-mismatch` `lto-obj-path` `lto-basic-block-sections`
`lto-basic-block-address-map` `no-lto-basic-block-address-map` `lto-unique-basic-block-section-names`
`no-lto-unique-basic-block-section-names` `lto-whole-program-visibility`
`no-lto-whole-program-visibility` `lto-validate-all-vtables-have-type-infos`
`no-lto-validate-all-vtables-have-type-infos` `lto-known-safe-vtables` `lto-library` `lto-adapter`
`opt-remarks-filename` `opt-remarks-format` `opt-remarks-passes` `opt-remarks-hotness-threshold`
`opt-remarks-with-hotness` `thinlto-cache-dir` `thinlto-cache-policy` `thinlto-jobs` `thinlto-distributor`
`thinlto-distributor-arg` `thinlto-remote-compiler` `thinlto-remote-compiler-arg`
`thinlto-remote-compiler-prepend-arg` `thinlto-single-module` `fat-lto-objects` `no-fat-lto-objects`
`strip-lto-sections`

## Static executables only

These need the [static stages](link-reference.md#from-inputs-to-output), which
link freestanding programs. For any
other output they are an error.

- RISC-V relaxation through the global pointer: `relax-gp` `no-relax-gp`
- [COMMON rules](link-reference.md) of a given linker: `no-fortran-common`

## Out of scope

Each of these gives an error that names the option. [The comparison](system-link.md#comparing-other-linkers) with another
linker's file does accept `--compress-debug-sections=zstd`, `-z retpolineplt`, and
`--strip-all` with `--emit-relocs`.

Placement, which a linker script can control: `Tldata-segment` `Trodata-segment`
`dT` `default-script` `qmagic` `section-ordering-file` `section-order` `section-align`
`physical-image-base` `filler` `rosegment-gap` `spare-program-headers` `split-by-file`
`split-by-reloc` `split-stack-adjust-size` `enable-non-contiguous-regions` `discard-section`
`no-discard-section` `shuffle-sections` `reverse-sections` `randomize-section-padding` `mri-script`
`compress-sections` `zero-to-bss` `no-ctors-in-init-array`

Reports about the link: `print-map-discarded` `print-map-locals` `print-output-format` `print-sysroot` `print-symbol-order`
`print-symbol-counts` `print-dependencies` `why-live` `time-trace`
`time-trace-file` `time-trace-granularity` `help` `help-all` `help-hidden` `target-help`

Errors on request: `error-handling-script` `assert`

Extra files, notes and copies of the inputs: `reproduce` `repro` `remap-inputs` `remap-inputs-file`
`separate-debug-file` `enable-linker-version` `out-implib` `in-implib` `cmse-implib`
`thinlto-emit-imports-files` `thinlto-emit-index-files` `thinlto-index-only` `thinlto-object-suffix-replace`
`thinlto-prefix-replace` `lto-emit-asm` `lto-emit-llvm`

Rare changes to symbols and libraries:
`strip-debug-gdb` `strip-debug-non-line` `define-common`
`no-define-common` `default-imported-symver`
`weak-unresolved-symbols` `dependent-libraries`
`relocatable-merge-sections` `incremental-` `start-stop`

Android and memory tagging: `android-memtag-note` `use-android-relr-tags` `no-use-android-relr-tags`
`apply-dynamic-relocs`

Changes to generated code: `branch-to-branch` `no-branch-to-branch` `tls-optimize` `no-tls-optimize`
`basic-block-sections` `inline-optimize` `no-inline-optimize` `optimize-bb-jumps` `no-optimize-bb-jumps`

Other architectures: `EB` `be8` `be32` `fix-arm1176` `no-fix-arm1176` `fix-cortex-a8` `no-fix-cortex-a8`
`fix-cortex-a53-835769` `no-fix-cortex-a53-835769`
`fix-stm32l4xx-629360` `fix-v4bx` `fix-v4bx-interworking` `vfp11-denorm-fix` `use-blx` `long-plt` `no-long-plt`
`merge-exidx-entries` `no-merge-exidx-entries` `target1-abs` `target1-rel` `target2` `thumb-entry` `pic-veneer`
`stub-group-size` `stub-group-multi` `no-stub-group-multi` `execute-only` `mips-got-size` `embedded-relocs`
`bss-plt` `sdata-got` `got` `dotsyms` `no-dotsyms` `emit-stub-syms` `no-emit-stub-syms`
`plt-align` `no-plt-align` `plt-localentry` `no-plt-localentry` `plt-static-chain` `no-plt-static-chain`
`plt-thread-safe` `no-plt-thread-safe` `power10-stubs` `no-power10-stubs` `ppc476-workaround`
`no-ppc476-workaround` `pcrel-optimize` `no-pcrel-optimize` `save-restore-funcs` `no-save-restore-funcs`
`tls-get-addr-optimize` `no-tls-get-addr-optimize` `tls-get-addr-regsave` `no-tls-get-addr-regsave`
`toc-optimize` `no-toc-optimize` `toc-sort` `no-toc-sort` `no-multi-toc` `no-opd-optimize`
`non-overlapping-opd` `no-pipeline-knowledge` `s390-pgste` `vle-reloc-fixup` `task-link`

Options of PE and Mach-O linkers, or of the driver itself: `fuse-ld` `add-stdcall-alias` `base-file`
`disable-large-address-aware` `dll` `dll-verbose` `export` `forceinteg` `install_name` `msvc-c2` `msvc-c2-bc26` `msvc-ltcg`
`no-bind` `no-isolation` `personality` `subsystem` `undefined-treatment` `wdmdriver` `debug` `rsp-quoting` `lto-` `opt-remarks-`

## Keywords of `-z`

Supported: `now` `lazy` `relro` `norelro` `defs` `undefs` `muldefs` `execstack` `noexecstack` `stack-size`
`max-page-size` `pack-relative-relocs` `nopack-relative-relocs` `nocopyreloc` `origin` `global` `globalaudit`
`dynamic-undefined-weak` `nodynamic-undefined-weak`
`initfirst` `interpose` `loadfltr` `nodefaultlib` `nodelete` `nodlopen` `nodump` `ibt` `force-ibt` `shstk`
`unique` `nounique`

Accepted without effect, because the output already behaves that way or only its layout would change:
`separate-code` `noseparate-code` `separate-loadable-segments` `common-page-size` `ibtplt` `text` `notext`
`textoff` `combreloc` `nocombreloc` `copyreloc` `rela` `sectionheader` `keep-text-section-prefix`
`nokeep-text-section-prefix` `nomark-plt` `norewrite-endbr` `nounique-symbol` `report-relative-reloc`
`noextern-protected-data` `nostart-stop-gc` `nomemory-seal` `cet-report` `lam-report`
`lam-u48-report` `lam-u57-report`

`-z noseparate-code` in GNU mode and `--no-rosegment` in LLD's mode let read-only data share a LOAD with code, so that it is executable too. The Lean linker still keeps the
two apart, but the claims and the audit accept such a file from another linker (`Job.sharesCode`). Without these options, and for any other permission, a LOAD must have exactly
those of its sections. [The test](../verification/link_reference_shared_code.py) has both kinds.

A text relocation is an error with either setting. Outside of `--flavor ld.lld`, `force-ibt` has no effect, as in GNU ld. With `--flavor ld.lld`, `unique` and `nounique` have none, as in LLD.

Out of scope: `rel` `retpolineplt` `mark-plt` `call-nop` `noreloc-overflow` `nosectionheader` `nognustack`
`execstack-if-needed` `start-stop-gc`
`start-stop-visibility` `common` `nocommon` `unique-symbol` `x86-64-baseline` `x86-64-v2`
`x86-64-v3` `x86-64-v4` `rewrite-endbr` `lam-u48` `lam-u57` `memory-seal` `rodynamic` `indirect-extern-access`
`noindirect-extern-access` `execute-only` `force-bti` `pac-plt` `gcs`
`gcs-report` `gcs-report-dynamic` `bti-report` `dead-reloc-in-nonalloc` `memtag-mode`

## Patterns for C++ names

`extern "C++"` in a version script or dynamic list compares its patterns with the text that `c++filt -i` prints for a name, such as
`shapes::Shape::name() const` or `typeinfo for shapes::Shape`. A name that isn't mangled stands for itself. The template functions among them start with their result type.

[CppDemangle](../verification/CppDemangle.lean) writes that text. Nothing is proved about it, so [the claim about whole links](link-claim.md#what-it-does-not-say) leaves out every link
with such patterns, even if they are plain names. The condition can go if somebody proves that the text is the one that the ABI describes. Every name of an object is compared with such patterns, not only those that a script means, so a reader of a few simple forms is not enough.
[A test](../verification/cpp_demangle.py) compares it with `c++filt` for the names of the C++ library and of templates in C++20. By hand, it was compared with binutils 2.42 on 277,861 names, those of the C++ library, LLVM,
Clang, Boost, protobuf, gRPC, Qt, OpenCV, WebKit, ICU and others, and of code that GCC 13, Clang 18 and Clang 23 didn't optimize. All agree, except one for which it gives no text.
Names that binutils 2.42 can't read stay as they are: template arguments with their kind (`Tn`), and most requirements of C++20. A newer version may read them.

The link fails if a name that it defines has no text: Rust's names, and rare forms such as vendor qualifiers with arguments. LLD writes C++ names in its own way (`>>` instead of `> >`), so these patterns are an error in its mode.
The [short description](short-dynamic.md) has no meaning for scripts with `extern "C++"`.
