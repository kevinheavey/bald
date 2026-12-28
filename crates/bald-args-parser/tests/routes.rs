//! `bald_args_plain::words::front` takes the start of a GNU command line past the
//! other handlers. Both routes must read every word alike.
mod spellings;

use bald_args_common::{GcReport, InputKind};
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::Magic;
use bald_args_parser::parse_options;
use bald_args_plain::words::front;
use bald_args_state::ParseState;
use std::{collections::BTreeSet, ops::ControlFlow};

/// What the words of `bald-args-plain` can change, and what the handlers before it could.
fn seen(state: &ParseState<'_>, diagnostics: &Diagnostics) -> String {
    let (common, layout, link, dynamic) = (&state.common, &state.elf_layout, &state.elf_link, &state.elf_dynamic);
    let inputs: Vec<_> = state
        .input
        .inputs
        .iter()
        .map(|i| {
            let name = match &i.kind {
                InputKind::Lib(name) => format!("-l{name}"),
                kind @ (InputKind::File(_)
                | InputKind::NativeFile(_)
                | InputKind::ScriptFile(_)
                | InputKind::Framework(_)) => format!("{:?}", kind.file_path()),
            };
            let scope = (i.direct, i.as_needed, i.copy_needed, i.whole_archive, i.link_static, i.binary, i.lazy);
            (name, scope, i.weak, i.group, i.script_applied)
        })
        .collect();
    let input = &state.input;
    let scope = (input.as_needed, input.copy_needed, input.whole_archive, input.link_static, input.group());
    let rest = (input.lld_options, &input.default_dirlist, state.input_stack.len(), &input.lib_dirs);
    let mode = (common.mode.lld(), common.mode.pie(), common.mode.relocatable(), common.mode.resolve(false));
    let shared = (common.mode.shared(), common.args.pe_dll_option, &common.args.output, common.args.output_explicit);
    let kept = (
        common.args.strip_all,
        common.args.strip_debug,
        common.args.discard_locals,
        format!("{:?}", common.args.temporaries),
        &common.args.soname,
        common.args.fatal_warnings,
        common.generic_ppc,
    );
    let sections = (
        layout.args.gc_sections,
        layout.args.eh_frame_hdr,
        layout.eh_frame_hdr_explicit,
        format!("{:?}", layout.args.hash_style),
        &layout.args.dynamic_linker,
        (layout.args.dynamic_linker_given, layout.args.dynamic_linker_long),
        layout.static_mode,
        layout.lld_nmagic,
        format!("{:?}", layout.args.magic),
    );
    let z_state = &link.z;
    let z = z_state;
    let z = (
        (z.now, z.relro, z.relro_explicit, z.execstack, z.no_section_headers, z.pack_relative_relocs),
        (z.keep_text_section_prefix, z.flags.no_combreloc, z.flags.no_copy_reloc, z.flags.notext, z.flags.nognustack),
        (z.flags.dynamic_rela, z.flags.symbols.dynamic_undefined_weak, z.flags.symbols.start_stop_gc),
        (z.unresolved.objects(), z.unresolved.libraries(), z.unresolved.resolve(false).no_undefined()),
        (format!("{:?}", z.multiple_definitions), z.flags.dt_flags, z.flags.dt_flags_1, z.flags.gnu_flags_1),
        (z.flags.execstack_if_needed, state.diagnostics.args.warn_textrel),
    );
    let targets = (format!("{:?}", link.args.target_options), &link.ignored_z, link.args.relocatable_constructors);
    let plugins = (&link.args.plugin, &link.args.plugins, &link.args.plugin_opts, &link.args.lld_driver_plugin);
    let ignored: Vec<_> = state.relink_ignored_args.iter().collect();
    let undefined: Vec<_> = dynamic.args.undefined.iter().map(|name| name.to_vec()).collect();
    let names = (
        (&common.args.rpath, &common.args.init, &link.args.fini, &link.args.sysroot, &link.args.ignore_unresolved),
        (&dynamic.args.rpath_link, &dynamic.args.audit, &dynamic.args.depaudit, &dynamic.args.filter),
        (&dynamic.args.auxiliary, &dynamic.args.require_defined, &dynamic.args.wrap, &layout.args.keep_unique),
    );
    let settings = (
        (link.args.export_dynamic, link.args.gnu_unique, link.args.fortran_common, common.icf),
        (dynamic.args.legacy_rpath, format!("{:?}", dynamic.args.bsymbolic), dynamic.args.no_undefined_version),
        (state.optimization.args.relax, state.optimization.args.emit_relocs, layout.args.print_icf_sections),
    );
    let choices = (
        (
            &link.args.orphan_handling,
            &layout.args.compress_debug,
            z_state.packing_format.resolve(false).map(|p| (p.relr(), p.android())),
        ),
        (&common.args.map_file, common.empty_map_file, common.print_map),
        (common.args.image_base, z_state.max_page_size, z_state.mark_plt, z_state.separate_code),
        (
            z_state.flags.stack_size,
            z_state.flags.memory_seal,
            z_state.flags.unique_locals,
            z_state.flags.report_relative,
        ),
        format!("{:?}", z_state.flags.cet),
        (&common.args.dependency_file, common.information.no_standard_libraries, state.pe.no_default_libraries),
        (link.unresolved_diagnostics.action(false), link.unresolved_diagnostics.action(true)),
    );
    let names_ = ["listed", "other", "_Znwm", "_ZTI1a", "_ZTS1a"].map(str::as_bytes);
    let list = dynamic.args.dynamic_list.as_ref();
    let exports = (
        list.map(|list| names_.map(|name| (list.matches(name, false), list.matches(name, true)))),
        (dynamic.dynamic_list_explicit, dynamic.args.dynamic_list_symbolic, dynamic.args.dynamic_data),
        (&dynamic.args.exclude_libs, dynamic.exports.len()),
        (&state.script.input_format_events, &common.information.output_format),
        (state.optimization.args.oformat.is_some(), state.optimization.args.oformat_explicit),
        (common.args.no_warnings, diagnostics.recovering_errors(), diagnostics.silenced(), diagnostics.demangles()),
        (dynamic.version_text.len(), &common.args.aux_files, common.aux_hash),
        (&dynamic.args.defsyms, &dynamic.args.defsym_aliases, &dynamic.defsym_exprs, dynamic.defsym_order.len()),
        (&dynamic.args.extraction_definitions, dynamic.cli_script_order.as_ref().map(|order| order.events.len())),
    );
    let reports = &state.diagnostics.args;
    let optimization = &state.optimization.args;
    let hints = (
        (reports.warn_common, reports.warn_execstack, reports.warn_execstack_explicit, reports.error_execstack),
        (reports.warn_rwx_segments, reports.warn_rwx_explicit, reports.error_rwx_segments, reports.cref),
        (format!("{:?} {:?}", link.args.sort_common, layout.args.section_order), &layout.args.package_metadata),
        (reports.gdb_index, reports.debug_names, reports.no_warn_search_mismatch, state.script.linker_version),
        (
            link.args.dependent_libraries,
            link.args.verbose,
            matches!(link.args.gc_report, GcReport::Disabled),
            link.args.fat_lto_objects,
        ),
        (common.args.quick_exit, common.args.fork, z_state.flags.no_warn_mismatch, layout.args.warn_symbol_ordering),
        (optimization.check_sections, format!("{:?}", optimization.call_graph_profile_sort), optimization.big_endian),
        (optimization.execute_only, layout.args.content.apply_dynamic_relocs, layout.args.rosegment),
        (layout.args.control.gnu_rosegment, layout.args.no_ld_generated_unwind_info),
        (layout.args.ignore_function_address_equality, layout.args.ignore_data_address_equality),
        (common.threads.workers(), diagnostics.color_enabled(), state.pe.force_exe_suffix, link.args.gc_keep_exported),
    );
    // Each name comes once, so the order means nothing.
    let starts: std::collections::BTreeMap<_, _> = layout.args.section_start.iter().map(|(k, v)| (k, v)).collect();
    let lists = (
        (common.args.trace, optimization.print_memory_usage, matches!(link.args.gc_report, GcReport::DefaultStream)),
        (common.print_version, common.args.stats, link.args.incremental, link.args.incremental_requested),
        (layout.args.magic == Magic::OMagic, layout.args.magic == Magic::NMagic, layout.lld_nmagic),
        &link.reports.traced,
        (starts, layout.args.control.short_segment_starts),
    );
    let macho = &state.macho;
    let macho = (macho.static_executable, macho.bundle, macho.no_pie, macho.pie, macho.demangle, macho.optimize);
    let emulation = (
        state.optimization.args.emulation,
        state.optimization.args.osabi,
        state.optimization.args.merge_sections,
        &state.optimization.emulation_error,
        state.optimization.args.arm.bare_metal,
        state.pe.machine,
        state.pe.lld_link,
    );
    let symbols = (&link.args.just_symbols, &link.args.just_symbol_positions);
    format!(
        "{symbols:?} {inputs:?}\n{scope:?} {rest:?}\n{mode:?} {shared:?}\n{kept:?}\n{sections:?} {:?} {:?}\n{z:?}\n{targets:?} {plugins:?} \
         {ignored:?} {undefined:?}\n{names:?}\n{settings:?}\n{choices:?}\n{exports:?}\n{hints:?} {lists:?}\n{macho:?}\n{emulation:?}",
        layout.build_id, common.args.entry
    )
}

fn outcome(words: &[&str]) -> String {
    let diagnostics = Diagnostics::default();
    let selected = bald_args_pe_gnu::ParserDriver::select(Some("ld.bfd".as_ref()), &[], false, None);
    let target = bald_args_parse_macho::dylib_versions::Target::Options;
    match parse_options(
        (&diagnostics, &mut Vec::new()),
        (None, Default::default(), selected),
        Default::default(),
        None,
        None,
        None,
        (words, target, None),
    ) {
        Ok(ControlFlow::Continue(state)) => {
            format!("{}\nwarnings: {}", seen(&state, &diagnostics), diagnostics.warnings())
        }
        Ok(ControlFlow::Break(_)) => "information".into(),
        Err(error) => format!("{error:#}"),
    }
}

#[test]
fn both_routes_read_every_word_alike() {
    let mut words = spellings::gnu();
    words.extend(
        [
            "",
            "-",
            "--",
            "a=b.o",
            "-L",
            "-L=x",
            "-Lx=y",
            "-l:a.o",
            "-l=x",
            "-ox=y",
            "-o=x",
            "-O",
            "-O0",
            "-O1",
            "-O2",
            "-O3",
            "-O4",
            "-plugin-opt=-fresolution=",
            "-plugin-opt=-fresolution=/tmp/ccA.res",
        ]
        .map(str::to_owned),
    );
    let mut differ = BTreeSet::new();
    for word in &words {
        let joined = ["=x", "=", "x", "=x=y"].map(|value| format!("{word}{value}"));
        for word in std::iter::once(word).chain(&joined) {
            for next in ["a.o", "now", "text", "defs", "unknown", "elf_x86_64", "elf32ppc", "-Bstatic", ""] {
                for line in [
                    &["first.o", word.as_str(), next, "-Bdynamic", "last.o"][..],
                    &["--push-state", word, next, "-r", "--pop-state", "-z", "norelro"],
                    &["first.o", word],
                ] {
                    // `front` does not know -g, which does nothing.
                    let general = [&["-qmagic"], line].concat();
                    if outcome(line) != outcome(&general) {
                        differ.insert(format!("{line:?}"));
                    }
                }
            }
        }
    }
    let shown: Vec<_> = differ.iter().take(40).cloned().collect();
    assert!(differ.is_empty(), "{} lines differ:\n{}", differ.len(), shown.join("\n"));
}

#[test]
fn both_routes_read_every_keyword_and_target_alike() {
    let keywords = "now lazy relro norelro defs undefs muldefs execstack noexecstack execstack-if-needed nognustack \
        copyreloc nocopyreloc combreloc nocombreloc text notext textoff sectionheader nosectionheader rel rela origin \
        keep-text-section-prefix nokeep-text-section-prefix pack-relative-relocs nopack-relative-relocs global \
        globalaudit dynamic-undefined-weak nodynamic-undefined-weak start-stop-gc nostart-stop-gc unique nounique \
        initfirst interpose loadfltr nodefaultlib nodelete nodlopen nodump ibt force-ibt shstk ibtplt \
        stack-size=0x10000 stack-size=0 stack-size=9223372036854775808 stack-size=010 max-page-size=0x1000 max-page-size=0 \
        max-page-size=3 max-page-size=0400 max-page-size= common-page-size=4096 separate-code noseparate-code \
        separate-loadable-segments report-relative-reloc nomark-plt mark-plt norewrite-endbr nounique-symbol \
        unique-symbol nomemory-seal noextern-protected-data retpolineplt unknown";
    let targets = "elf_x86_64 elf_amd64 elf32_x86_64 elf_i386 aarch64linux aarch64elf aarch64linuxb elf64lriscv elf64lppc \
        elf64loongarch armelf_linux_eabi armelf elf64_s390 m68kelf shlelf_linux shlelf elf32ppclinux elf32ppc \
        elf64_sparc elf_x86_64_fbsd gldelf_x86_64 unknown";
    for (option, words) in [("-z", keywords), ("-m", targets)] {
        for word in words.split(' ').filter(|word| !word.is_empty()) {
            for before in ["elf32ppc", "aarch64elf", "unknown"] {
                let line = ["-m", before, "a.o", option, word, "-z", "norelro"];
                let general = [&["-qmagic"], &line[..]].concat();
                assert_eq!(outcome(&line), outcome(&general), "{line:?}");
            }
        }
    }
}

#[test]
fn both_routes_read_every_choice_alike() {
    let options = "sort-common sort-section icf hash-style orphan-handling unresolved-symbols build-id compress-debug-sections pack-dyn-relocs \
        image-base Ttext-segment Ttext Tdata Tbss architecture gpsize hash-size max-cache-size flto-partition demangle";
    let values = "ascending descending name alignment none safe all sysv gnu both place warn error discard ignore-all report-all ignore-in-object-files \
        ignore-in-shared-libs sha1 tree md5 fast sha256 0x12 0x12-aB:3f 0x-12: 0x1-234 0x123 0x- 0xgg 0X12 zlib zlib-gabi zlib-gnu zstd relr android android+relr \
        None GNU Place ZLIB 0x400000 0X10 4096 0 00 +1 -1 ff 0x 0xg 10000000000000000 ffffffffffffffff unknown";
    for option in options.split(' ') {
        for value in values.split(' ').filter(|value| !value.is_empty()).chain([""]) {
            let joined = [format!("--{option}={value}"), format!("-{option}={value}"), format!("--{option}={value}=x")];
            let two = format!("--{option}");
            let lines = joined.iter().map(|word| vec!["-z", "defs", word, "a.o", "b.o"]);
            for line in lines.chain([vec!["-z", "defs", &two, value, "a.o"], vec!["a.o", &two]]) {
                let general = [&["-qmagic"], &line[..]].concat();
                assert_eq!(outcome(&line), outcome(&general), "{line:?}");
            }
        }
    }
}

#[test]
fn both_routes_read_warnings_and_exports_alike() {
    let mut words = Vec::new();
    for option in ["w", "no-warnings", "fatal-warnings", "no-fatal-warnings", "warn-unresolved-symbols"] {
        words.extend([format!("-{option}"), format!("--{option}")]);
    }
    for option in ["dynamic-list-data", "dynamic-list-cpp-new", "dynamic-list-cpp-typeinfo"] {
        words.push(format!("--{option}"));
    }
    for option in ["export-dynamic-symbol", "exclude-libs"] {
        for value in ["listed", "list*", "[[:alpha:]]isted", "[a", "a,b", "a:b", "", "ALL", "a=b"] {
            words.push(format!("--{option}={value}"));
        }
    }
    // Files of the same name in two directories, and one that is not there.
    let scratch = std::env::temp_dir().join(format!("bald-routes-{}", std::process::id()));
    for (dir, name) in [("one", "listed"), ("two", "other")] {
        std::fs::create_dir_all(scratch.join(dir)).unwrap();
        std::fs::write(scratch.join(dir).join("names"), format!("{{ {name}; }};")).unwrap();
        words.push(format!("-L{}", scratch.join(dir).display()));
    }
    for option in ["version-script", "dynamic-list", "export-dynamic-symbol-list"] {
        words.extend([format!("--{option}=names"), format!("--{option}=missing"), format!("--{option}")]);
    }
    let numbers = ["a=1", "a=0x10", "a=0X1F", "a=010", "a=0", "a=0x", "a=+1", "a=-1", "a=18446744073709551616", "a= 1"];
    let others = [
        "a",
        "a=",
        "=1",
        "a=b",
        "a=b+1",
        "a b=1",
        "1a=1",
        "a+=1",
        "a/b=1",
        ".=1",
        "a.b$c_1=2",
        "a=1=2",
        "PROVIDE(a=1)",
    ];
    for value in numbers.into_iter().chain(others) {
        words.push(format!("--defsym={value}"));
        words.push(value.into());
    }
    words.extend(["--defsym".into(), "first.o".into(), "--start-group".into()]);
    for option in ["format", "oformat"] {
        for value in ["elf64-x86-64", "default", "elf", "binary", ""] {
            words.push(format!("--{option}={value}"));
        }
        words.push(format!("--{option}"));
    }
    words.push("elf64-x86-64".into());
    words.push("-b".into());
    words.push("--export-dynamic-symbol".into());
    words.push("--exclude-libs".into());
    for first in &words {
        for second in &words {
            for next in ["listed", "names"] {
                let line = [first, second.as_str(), next, "a.o"];
                let general = [&["-qmagic"], &line[..]].concat();
                assert_eq!(outcome(&line), outcome(&general), "{line:?}");
            }
        }
    }
    std::fs::remove_dir_all(scratch).unwrap();
}

#[test]
fn a_compiler_needs_no_other_handler() {
    let words = [
        ["-z", "relro", "--hash-style=gnu", "--build-id", "--eh-frame-hdr", "-m", "elf_x86_64"],
        ["-pie", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-o", "a.out", "crt1.o", "-L/usr/lib"],
        ["main.o", "-lgcc", "--as-needed", "-lgcc_s", "--no-as-needed", "-lc", "crtn.o"],
    ]
    .concat();
    assert_eq!(front(&words, &mut ParseState::default()), words.len());
    assert_eq!(front(&["-qmagic", "main.o"], &mut ParseState::default()), 0);
}

/// GCC names a new resolution file in every link, which is no reason to link
/// again. The same word as another option's value is.
#[test]
fn a_relink_ignores_options_but_not_equal_values() {
    const FILE: &str = "-plugin-opt=-fresolution=/tmp/ccA.res";
    let ignored = |words: &[&str], expected: &[usize]| {
        // Equal literals can share an address, unlike the words of a command.
        let owned: Vec<_> = words.iter().map(|&word| word.to_owned()).collect();
        let words = &owned.iter().map(String::as_str).collect::<Vec<_>>()[..];
        let diagnostics = Diagnostics::default();
        let selected = bald_args_pe_gnu::ParserDriver::select(Some("ld.bfd".as_ref()), &[], false, None);
        let outcome = parse_options(
            (&diagnostics, &mut Vec::new()),
            (None, Default::default(), selected),
            Default::default(),
            None,
            None,
            None,
            (words, bald_args_parse_macho::dylib_versions::Target::Options, None),
        );
        let Ok(ControlFlow::Continue(state)) = outcome else { panic!("{words:?}") };
        // The identity of a command passes over these words in the order of the command.
        let mut rest = words.iter().enumerate();
        let found: Vec<_> = (state.relink_ignored_args.iter())
            .map(|word| rest.find(|(_, other)| std::ptr::eq(word, **other)).expect("in order").0)
            .collect();
        assert_eq!(found, expected, "{words:?}");
    };
    ignored(&["-plugin", "p.so", FILE, "main.o"], &[2]);
    ignored(&["-plugin", "p.so", FILE, "-plugin", "q.so", FILE], &[2, 5]);
    ignored(&["-o", FILE, "main.o"], &[]);
    ignored(&["-plugin", "p.so", FILE, "-o", FILE], &[2]);
    ignored(&["main.o", "--stats"], &[1]);
    ignored(&["-plugin", "p.so", FILE, "main.o", "--stats"], &[2, 4]);
    ignored(&["--stats", "-plugin", "p.so", FILE, "main.o"], &[0, 3]);
    ignored(&["-o", "--stats", "main.o"], &[]);
    ignored(&["-o", "--stats", "--stats"], &[2]);
    ignored(&["--stats", "-e", "--stats", "main.o"], &[0]);
    ignored(&["--stats", "--stats", "--no-fork", "-e", "--stats"], &[0, 1, 2]);
    ignored(&["-pie", "--stats", "-stats", "-e", "--no-fork", "--no-fork"], &[1, 2, 5]);
    ignored(&["--entry=x", "--stats", "-z", "now", FILE], &[1, 4]);
}

/// Words that change no program. The second word shows which of two wins.
#[test]
fn both_routes_read_every_hint_alike() {
    let words = "-Qy --accept-unknown-input-arch --no-accept-unknown-input-arch --check-uleb128 --no-check-uleb128 \
        --ctf-variables --no-ctf-variables --ctors-in-init-array --detach --no-detach --disable-linker-version \
        --disable-multiple-abs-defs --keep-files-mapped --no-keep-files-mapped --keep-memory --no-keep-memory \
        --map-whole-files --no-map-whole-files --mmap-output-file --no-mmap-output-file \
        --no-detect-odr-violations --no-enum-size-warning --no-wchar-size-warning --no-print-map-discarded \
        --no-print-map-locals --posix-fallocate --no-posix-fallocate --preread-archive-symbols \
        --reduce-memory-overheads --strip-discarded --no-strip-discarded --strip-lto-sections --text-reorder \
        --no-text-reorder --vs-diagnostics --warn-alternate-em --warn-constructors --no-warn-constructors \
        --warn-drop-version --no-warn-drop-version --warn-ifunc-textrel --no-warn-ifunc-textrel \
        --warn-multiple-gp --warn-once --warn-search-mismatch --xosegment --no-xosegment \
        --no-copy-dt-needed-entries --no-add-needed --no-dependent-libraries --verbose --no-print-gc-sections \
        --quick-exit --no-quick-exit --fork --no-warn-mismatch --check-sections --no-check-sections \
        --no-call-graph-profile-sort -EL --no-execute-only --warn-symbol-ordering --no-warn-symbol-ordering \
        --no-apply-dynamic-relocs --rosegment --no-rosegment --ld-generated-unwind-info \
        --no-ld-generated-unwind-info --fat-lto-objects --no-fat-lto-objects --ignore-function-address-equality \
        --ignore-data-address-equality --warn-common --no-warn-common --warn-execstack --warn-execstack-objects \
        --no-warn-execstack --no-error-execstack --warn-rwx-segments --no-warn-rwx-segments \
        --no-error-rwx-segments --gdb-index --no-gdb-index --debug-names --no-debug-names \
        --no-warn-search-mismatch --no-cref \
        --enable-linker-version --copy-dt-needed-entries --error-execstack --error-rwx-segments --cref --execute-only \
        --apply-dynamic-relocs --print-gc-sections --no-threads --threads=3 --threads --no-color-diagnostics \
        --color-diagnostics --color-diagnostics=always --force-exe-suffix --gc-keep-exported --no-omagic --no-nmagic \
        -g --demangle --demangle=none --demangle=rust --demangle=bad --gpsize=8 --gpsize=x -G8 --hash-size=0 --hash-size=0x10 --hash-size=x \
        --max-cache-size=5 --max-cache-size=1K --flto-partition=one -flto-partition=one -t --trace -cref --trace-symbol=x -trace-symbol=y -yz --print-memory-usage -n -N -Ttext=1000 -Ttext=0X20 -Tdata=0x3000 -Tbss=5 -Tbss=0x -Tdata=bad --Ttext=1 \
        -v -V --incremental --no-incremental --sort-common --sort_common --sort-common=ascending -sort-common \
        --package-metadata --package-metadata={} --package-metadata=bad --package-metadata= -package-metadata=[] -package-metadata -w \
        --fatal-warnings \
        --omagic --nmagic -r --gc-sections";
    let words: Vec<_> = words.split(' ').filter(|word| !word.is_empty()).collect();
    for first in &words {
        for second in &words {
            let line = ["a.o", first, "b.o", second, "libc.so"];
            let general = [&["-qmagic"], &line[..]].concat();
            assert_eq!(outcome(&line), outcome(&general), "{line:?}");
        }
    }
}

/// A letter and its value in one word, also where that can start a long name.
#[test]
fn both_routes_read_joined_letters_alike() {
    let mut words = std::collections::BTreeSet::new();
    for name in spellings::gnu() {
        let name = name.trim_start_matches('-');
        for (end, _) in name.char_indices().skip(1).chain([(name.len(), ' ')]) {
            words.insert(format!("-{}", &name[..end]));
        }
    }
    for value in [
        "main",
        "_start",
        "_ZN3foo3barEv",
        "a.b",
        "a-b",
        "x=y",
        "",
        "-",
        "1",
        "elf_x86_64",
        "elf_i386",
        "now",
        "text",
        "unique",
        "max-page-size=0x1000",
        "stack-size=1",
        "=now",
    ] {
        words.extend(
            ["e", "u", "m", "o", "h", "f", "P", "b", "F", "z", "y", "R", "G"].map(|letter| format!("-{letter}{value}")),
        );
    }
    let mut differ = Vec::new();
    for word in &words {
        let value = &word[2..];
        for line in
            [&["b.o", word.as_str(), "a.o"][..], &["b.o", word], &["b.o", "-G", value, "a.o"], &["b.o", "-y", value]]
        {
            let general = [&["-qmagic"], line].concat();
            if outcome(line) != outcome(&general) {
                differ.push(line.join(" "));
            }
        }
    }
    assert!(differ.is_empty(), "{} lines differ: {differ:?}", differ.len());
}

/// GNU ld has one policy for text relocations, so the order of these matters.
#[test]
fn both_routes_read_text_relocations_alike() {
    let words = [
        &["-z", "text"][..],
        &["-z", "notext"],
        &["-z", "textoff"],
        &["--warn-textrel"],
        &["--no-warn-textrel"],
        &["--warn-shared-textrel"],
        &["--no-warn-shared-textrel"],
    ];
    for first in words {
        for second in words {
            for third in words {
                let line = [first, second, third, &["a.o"]].concat();
                let general = [&["-qmagic"], &line[..]].concat();
                assert_eq!(outcome(&line), outcome(&general), "{line:?}");
            }
        }
    }
}

/// Long names with one dash, alone, with a value in the same word, and before one.
#[test]
fn both_routes_read_one_dash_alike() {
    let table = include_str!("../../bald-args-words/src/double.rs");
    let words: Vec<_> = table.lines().filter_map(|line| line.trim().strip_prefix('"')?.split('"').next()).collect();
    assert!(words.len() > 100);
    for word in words {
        for value in ["", "=", "=x", "=a=1", "=place", "=default", "=0x10000", "=ALL"] {
            let word = format!("{word}{value}");
            for next in ["a.o", "place", "a=1", "0x10000", "-shared"] {
                let line = ["--push-state", "--start-group", "b.o", word.as_str(), next, "c.o"];
                let general = [&["-qmagic"], &line[..]].concat();
                assert_eq!(outcome(&line), outcome(&general), "{line:?}");
            }
        }
    }
}

/// GNU ld's `-R` names a file for its symbols, or else a directory.
#[test]
fn both_routes_read_files_and_directories_after_r_alike() {
    let scratch = std::env::temp_dir().join(format!("bald-routes-r-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).unwrap();
    let file = scratch.join("symbols.o");
    std::fs::write(&file, "").unwrap();
    let archive = scratch.join("lib.a");
    std::fs::write(&archive, b"!<arch>\n").unwrap();
    let paths = [&file, &scratch, &archive].map(|path| path.to_str().unwrap().to_owned());
    let mut options = vec![vec!["b.o".to_owned()], vec!["-rpath=x".to_owned()]];
    for path in &paths {
        for option in ["-R", "-just-symbols", "--just-symbols"] {
            options.push(vec![option.into(), path.clone()]);
            options.push(vec![format!("{option}{}{path}", if option == "-R" { "" } else { "=" })]);
        }
    }
    for first in &options {
        for second in &options {
            let line: Vec<_> = first.iter().chain(second).map(String::as_str).chain(["a.o"]).collect();
            let general = [&["-qmagic"], &line[..]].concat();
            assert_eq!(outcome(&line), outcome(&general), "{line:?}");
        }
    }
    assert_eq!(outcome(&["-R", &paths[2], "a.o"]), outcome(&[&format!("-R{}", paths[2]), "a.o"]));
    // The first `-R` is a value.
    for value in [&["-o", "-R", &paths[0], "a.o"][..], &["-o", "-R", "-R", &paths[0], "a.o"]] {
        assert_eq!(outcome(value), outcome(&[&["-qmagic"], value].concat()));
    }
    let read = outcome(&["-R", &paths[0], "a.o"]);
    assert_ne!(read, outcome(&["-R", &paths[1], "a.o"]));
    std::fs::remove_dir_all(scratch).unwrap();
}
