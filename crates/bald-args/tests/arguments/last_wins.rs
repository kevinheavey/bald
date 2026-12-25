use bald_args_elf_formats::BuildIdHash;
use std::ffi::OsStr;
use std::ops::ControlFlow;
use std::path::PathBuf;

use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::{BuildId, OutputKind, UndefAction, Unresolved};
use bald_args_types::Args;

fn parse_as<'arg>(program: &str, argv: &'arg [&'arg str]) -> anyhow::Result<Args<'arg>> {
    let parsed = crate::support::driver(program, argv.iter().copied())?;
    match parsed {
        ControlFlow::Continue(args) => Ok(args),
        ControlFlow::Break(_) => anyhow::bail!("unexpected print request"),
    }
}

fn gnu<'arg>(argv: &'arg [&'arg str]) -> Args<'arg> {
    parse_as("ld.bfd", argv).unwrap()
}

fn lld<'arg>(argv: &'arg [&'arg str]) -> Args<'arg> {
    parse_as("ld.lld", argv).unwrap()
}

#[test]
fn no_undefined_and_unresolved_symbols_take_the_later_one() {
    for parse in [gnu, lld] {
        let args = parse(&["--unresolved-symbols=ignore-all", "--no-undefined", "a.o"]);
        assert!(args.elf.linking.no_undefined);
        assert_eq!(args.elf.linking.unresolved, Unresolved::IgnoreInSharedLibs);
        let args = parse(&["--unresolved-symbols=ignore-in-object-files", "-z", "defs", "a.o"]);
        assert!(args.elf.linking.no_undefined);
        assert_eq!(args.elf.linking.unresolved, Unresolved::ReportAll);
        let args = parse(&["--no-undefined", "--unresolved-symbols=ignore-all", "a.o"]);
        assert!(!args.elf.linking.no_undefined);
        assert_eq!(args.elf.linking.unresolved, Unresolved::IgnoreAll);
        let args = parse(&["-z", "defs", "--unresolved-symbols=ignore-in-shared-libs", "a.o"]);
        assert!(args.elf.linking.no_undefined);
    }
}

#[test]
fn lld_muldefs_survives_disabling_the_long_option() {
    assert!(lld(&["-z", "muldefs", "--no-allow-multiple-definition", "a.o"]).common.allow_multiple_def);
    assert!(lld(&["--no-allow-multiple-definition", "-zmuldefs", "a.o"]).common.allow_multiple_def);
    assert!(!lld(&["--allow-multiple-definition", "--no-allow-multiple-definition", "a.o"]).common.allow_multiple_def);
}

#[test]
fn lld_copyreloc_can_reenable_copy_relocations() {
    assert!(lld(&["-z", "nocopyreloc", "a.o"]).elf.linking.z_flags.no_copy_reloc);
    assert!(!lld(&["-z", "nocopyreloc", "-z", "copyreloc", "a.o"]).elf.linking.z_flags.no_copy_reloc);
}

#[test]
fn forced_output_keeps_the_drivers_unresolved_severity() {
    let args = gnu(&["--warn-unresolved-symbols", "--noinhibit-exec", "a.o"]);
    assert!(args.elf.linking.noinhibit_exec);
    assert_eq!(args.elf.linking.undef_action, UndefAction::Warn);
    let args = lld(&["--noinhibit-exec", "--error-unresolved-symbols", "a.o"]);
    assert_eq!(args.elf.linking.undef_action.diagnostic(true), UndefAction::Warn);
}

#[test]
fn lld_ignores_strip_options_in_a_relocatable_link() {
    let args = lld(&["-r", "-s", "a.o"]);
    assert!(!args.common.strip_all);
    let args = lld(&["-r", "-S", "a.o"]);
    assert!(!args.common.strip_debug);
    assert!(gnu(&["-r", "-s", "a.o"]).common.strip_all);
    assert!(lld(&["-s", "a.o"]).common.strip_all);
}

#[test]
fn gnu_keeps_only_the_last_filter() {
    let argv = ["-F", "a.so", "--filter=b.so", "-Fc.so", "a.o"];
    assert_eq!(gnu(&argv).elf.dynamic.filter, ["c.so"]);
    assert_eq!(lld(&["-F", "a.so", "--filter=b.so", "-F", "c.so", "a.o"]).elf.dynamic.filter, ["a.so", "b.so", "c.so"]);
}

#[test]
fn bare_build_id_is_sha1_for_both_drivers() {
    assert_eq!(lld(&["--build-id", "a.o"]).elf.layout.build_id, Some(BuildId::Hash(BuildIdHash::Sha1)));
    assert_eq!(gnu(&["--build-id", "a.o"]).elf.layout.build_id, Some(BuildId::Hash(BuildIdHash::Sha1)));
}

#[test]
fn gnu_y_appends_the_last_default_search_path_after_every_l() {
    let args = gnu(&["-La", "-Y", "/old", "-Y", "P,/x:/y", "-Lb", "a.o"]);
    let dirs: Vec<PathBuf> = ["a", "b", "/x", "/y"].map(PathBuf::from).into();
    assert_eq!(args.common.lib_dirs, dirs);
}

#[test]
fn gnu_takes_a_joined_auxiliary_name() {
    assert_eq!(gnu(&["-flibaux.so", "a.o"]).elf.dynamic.auxiliary, ["libaux.so"]);
    // Only -flto itself is an option for LTO.
    assert_eq!(gnu(&["-fltox.so", "a.o"]).elf.dynamic.auxiliary, ["ltox.so"]);
    assert!(parse_as("ld.lld", &["-flibaux.so", "a.o"]).is_err());
}

#[test]
fn lld_keeps_shared_beside_no_pie_and_refuses_it_with_pie() {
    for argv in [
        &["-shared", "-no-pie", "a.o"][..],
        &["-no-pie", "-shared", "a.o"],
        &["-Bshareable", "-no-pie", "a.o"],
        &["-shared", "-pie", "-no-pie", "a.o"],
    ] {
        assert_eq!(lld(argv).elf.output_kind, OutputKind::Shared, "{argv:?}");
    }
    for argv in [&["-shared", "-pie", "a.o"][..], &["-pie", "-shared", "a.o"], &["-shared", "-no-pie", "-pie", "a.o"]] {
        let error = parse_as("ld.lld", argv).err().expect("refused");
        assert!(format!("{error:#}").contains("-shared and -pie may not be used together"));
    }
    // GNU ld takes the last of them.
    assert_eq!(gnu(&["-shared", "-no-pie", "a.o"]).elf.output_kind, OutputKind::Executable);
    assert_eq!(gnu(&["-shared", "-pie", "a.o"]).elf.output_kind, OutputKind::Pie);
    assert_eq!(gnu(&["-pie", "-shared", "a.o"]).elf.output_kind, OutputKind::Shared);
}

#[test]
fn gnu_plugin_options_stay_with_the_plugin_they_follow() {
    let args = parse_as(
        "ld.bfd",
        &["-plugin", "gcc.so", "-plugin-opt=first", "-plugin", "llvm.so", "--plugin-opt", "second", "a.o"],
    )
    .unwrap();
    assert_eq!(args.elf.linking.plugins, [("gcc.so".to_string(), vec!["first".to_string()])]);
    assert_eq!(args.elf.linking.plugin.as_deref(), Some("llvm.so"));
    assert_eq!(args.elf.linking.plugin_opts, ["second"]);
}

#[test]
fn lld_ignores_collect2_plugin_routing_but_keeps_llvm_options() {
    let args = parse_as(
        "ld.lld",
        &[
            "-plugin",
            "liblto_plugin.so",
            "-plugin-opt=/gcc/lto-wrapper",
            "-plugin-opt=-fresolution=x",
            "-plugin-opt=-pass-through=-lgcc",
            "-plugin-opt=O2",
            "a.o",
        ],
    )
    .unwrap();
    assert!(args.elf.linking.plugins.is_empty());
    assert!(args.elf.linking.plugin.is_none());
    assert_eq!(args.elf.linking.plugin_opts, ["O2"]);
}

#[test]
fn gnu_no_pie_replaces_relocatable_like_any_other_output_type() {
    // GNU ld keeps one output type: -no-pie replaces -r, so a later -pie
    // only replaces a position-dependent executable.
    let args = gnu(&["-lr0", "-r", "-no-pie", "-lr1", "-Bdynamic", "-lr2"]);
    assert_eq!(args.elf.output_kind, OutputKind::Executable);
    assert_eq!(args.common.inputs.iter().map(|i| i.link_static).collect::<Vec<_>>(), [false, true, false]);
    assert_eq!(gnu(&["-no-pie", "-r", "a.o"]).elf.output_kind, OutputKind::Relocatable);
    // -r also does what -N does, so a later -pie is an unpaged PIE, which the
    // layout refuses where GNU ld does (PHDR not covered by a LOAD).
    assert_eq!(gnu(&["-r", "-no-pie", "a.o"]).elf.layout.magic, bald_args_elf::Magic::OMagic);
    assert_eq!(gnu(&["-r", "-no-pie", "--no-omagic", "-pie", "a.o"]).elf.output_kind, OutputKind::Pie);
    assert_eq!(gnu(&["-r", "-no-pie", "-pie", "a.o"]).elf.layout.magic, bald_args_elf::Magic::OMagic);
    for (argv, conflict) in [
        (&["-r", "-pie", "a.o"][..], "-pie"),
        (&["-r", "-no-pie", "-r", "-pie", "a.o"], "-pie"),
        (&["-r", "-shared", "a.o"], "-shared"),
        (&["-shared", "-r", "-no-pie", "a.o"], "-shared"),
        (&["-pie", "-r", "-no-pie", "a.o"], "-pie"),
        (&["-shared", "-pie", "-r", "a.o"], "-pie"),
    ] {
        let error = parse_as("ld.bfd", argv).err().expect("incompatible output kinds");
        assert_eq!(error.to_string(), format!("-r and {conflict} may not be used together"), "{argv:?}");
    }
}

#[test]
fn remaps_prefer_last_exact_before_globs_and_keep_backslashes_literal() {
    for rules in [
        vec!["--remap-inputs=x.o=a.o", "--remap-inputs=x.o=b.o"],
        vec!["--remap-inputs=x.*=a.o", "--remap-inputs=x.o=b.o"],
    ] {
        let mut argv = rules;
        argv.push("x.o");
        let args = lld(&argv);
        let remap = args.elf.optimization.input_remap().unwrap();
        assert_eq!(remap(std::path::Path::new("x.o"), usize::MAX), Some(PathBuf::from("b.o")));
    }
    for rule in [r"--remap-inputs=\x.o=a.o", r"--remap-inputs=x\.o=a.o"] {
        let argv = [rule, "x.o"];
        let args = lld(&argv);
        assert_eq!(args.elf.optimization.input_remap().unwrap()(std::path::Path::new("x.o"), usize::MAX), None);
    }
}

#[test]
fn macho_checks_only_the_selected_icf_mode() {
    for disable in ["-no_deduplicate", "--icf=none"] {
        let argv = ["-arch", "x86_64", "-O2", "--icf=safe_thunks", disable, "a.o"];
        let args = parse_as("ld64.lld", &argv).unwrap();
        assert_eq!(args.macho.deduplicate, Some(false));
        assert_eq!(args.common.icf, bald_args_common::IcfArg::None);
        assert!(args.macho.warnings.is_empty());
        let argv = ["-arch", "x86_64", disable, "--icf=safe_thunks", "a.o"];
        assert!(parse_as("ld64.lld", &argv).is_err_and(|error| error.to_string().contains("only supported on arm64")));
    }
}

#[test]
fn lld_z_cancellations_restore_section_order_and_remove_only_the_pac_target_request() {
    for (argv, enabled) in [
        (["-zlrodata-after-bss", "-zpac-plt", "-zforce-bti", "-znolrodata-after-bss", "-znopac-plt", "a.o"], false),
        (["-znolrodata-after-bss", "-znopac-plt", "-zforce-bti", "-zlrodata-after-bss", "-zpac-plt", "a.o"], true),
    ] {
        let diag = Diagnostics::default();
        let args = bald_test_support_par::par(|par| {
            parse_with_diagnostics_and_program(par, &diag, argv.into_iter(), Some(OsStr::new("ld.lld")))
        })
        .unwrap()
        .continue_value()
        .unwrap();
        assert_eq!(diag.warnings(), 0);
        assert_eq!(args.elf.layout.control.lrodata_after_bss, enabled);
        assert_eq!(args.elf.linking.z_flags.cet.pac_plt, enabled);
        let targets: Vec<_> = args.elf.linking.target_options.iter().map(|option| option.name()).collect();
        if enabled {
            assert_eq!(targets, ["force-bti", "pac-plt"]);
        } else {
            assert_eq!(targets, ["force-bti"]);
        }
    }
}

#[test]
fn macho_dylib_versions_use_independent_winners_before_validation() {
    for program in ["ld64.lld", "bald"] {
        let flags = [
            "-arch",
            "arm64",
            "-dylib",
            "-current_version",
            "bad",
            "-compatibility_version",
            "1..3",
            "-dylib_current_version",
            "4.5",
            "input.o",
        ];
        let args = parse_as(program, &flags).unwrap();
        assert_eq!(args.macho.current_version, Some(0x40500));
        assert_eq!(args.macho.compatibility_version, Some(0x10300));

        let flags = [
            "-arch",
            "arm64",
            "-platform_version",
            "macos",
            "11",
            "11",
            "-dylib",
            "-current_version",
            "C",
            "-dylib_compatibility_version",
            "K",
            "input.o",
        ];
        let error = parse_as(program, &flags).err().unwrap();
        assert_eq!(
            error.to_string(),
            "-dylib_compatibility_version K: malformed version\n-current_version C: malformed version"
        );

        let parsed = crate::support::driver(program, ["-arch", "arm64", "-current_version", "bad", "-help"]).unwrap();
        assert!(matches!(parsed, ControlFlow::Break(help) if help.contains("-platform_version")));
    }
}

#[test]
fn macho_missing_target_precedes_version_and_namespace_checks() {
    for program in ["ld64.lld", "bald"] {
        for (tail, expected) in [
            (&["-current_version", "-help"][..], "must specify -platform_version"),
            (&["-undefined", "suppress", "-current_version", "bad"][..], "must specify -platform_version"),
            (&["-current_version"][..], "-current_version: missing argument\nmust specify -platform_version"),
        ] {
            let flags = ["-arch", "arm64", "-dylib"];
            let parsed = bald_test_support_par::par(|par| {
                bald_args::parse_link(
                    par,
                    &Diagnostics::default(),
                    flags.into_iter().chain(tail.iter().copied()),
                    Some(OsStr::new(program)),
                    Default::default(),
                    &mut None.into(),
                    false,
                )
            });
            assert_eq!(parsed.err().unwrap().to_string(), expected);
        }
    }
}

#[test]
fn native_version_error_uses_the_input_header_only_for_a_link() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("extensionless");
    std::fs::write(&input, [0xcf, 0xfa, 0xed, 0xfe, 0x0c, 0, 0, 1]).unwrap();
    let flags = [input.to_str().unwrap(), "-current_version", "bad"];
    let parsed = parse_as("bald", &flags).err().unwrap();
    assert_eq!(parsed.to_string(), "-current_version bad: malformed version");
    let error = bald_test_support_par::par(|par| {
        bald_args::parse_link(
            par,
            &Diagnostics::default(),
            flags.into_iter(),
            Some(OsStr::new("bald")),
            Default::default(),
            &mut None.into(),
            false,
        )
    })
    .err()
    .unwrap();
    assert_eq!(error.to_string(), "must specify -platform_version");
}

#[test]
fn default_script_readability_and_entry_follow_the_selected_driver() {
    let dir = tempfile::tempdir().unwrap();
    let good = dir.path().join("good.ld");
    let missing = dir.path().join("missing.ld");
    std::fs::write(&good, "ENTRY(winner)\n").unwrap();
    let (good, missing) = (good.to_str().unwrap(), missing.to_str().unwrap());
    let flags = ["-dT", missing, "--default-script", good, "input.o"];
    assert_eq!(parse_as("ld.bfd", &flags).unwrap().common.entry.text(), "winner");
    let error = parse_as("ld.lld", &flags).err().unwrap().to_string();
    assert!(error.contains(missing), "{error}");
    std::fs::write(good, "ENTRY(winner) SECTIONS { .extra : { *(.extra) } } INSERT AFTER .text;\n").unwrap();
    for flag in ["-T", "-dT"] {
        let flags = [flag, good, "input.o"];
        assert_eq!(parse_as("ld.bfd", &flags).unwrap().common.entry.text(), "_start");
        assert_eq!(parse_as("ld.lld", &flags).unwrap().common.entry.text(), "winner");
    }
}

#[test]
fn a_directive_only_gnu_replacement_removes_the_builtin_insert_anchor() {
    let dir = tempfile::tempdir().unwrap();
    let insert = dir.path().join("insert.ld");
    let entry = dir.path().join("entry.ld");
    std::fs::write(&insert, "SECTIONS { .extra : { *(.extra) } } INSERT AFTER .text;").unwrap();
    std::fs::write(&entry, "ENTRY(early)").unwrap();
    let (insert, entry) = (insert.to_str().unwrap(), entry.to_str().unwrap());
    for words in [["-T", insert, "-dT", entry, "input.o"], ["-dT", entry, "-T", insert, "input.o"]] {
        let error = parse_as("ld.bfd", &words).err().unwrap().to_string();
        assert!(error.contains(".text not found for insert"), "{error}");
    }
}

#[test]
fn lldmingw_supplies_only_the_default_for_data_auto_import() {
    for (flags, expected) in [
        (&["input.obj"][..], None),
        (&["/lldmingw", "input.obj"], Some(true)),
        (&["/auto-import:no", "/lldmingw", "input.obj"], Some(false)),
        (&["/lldmingw", "/auto-import:no", "input.obj"], Some(false)),
        (&["/auto-import:no", "/lldmingw", "/auto-import", "input.obj"], Some(true)),
        (&["/auto-import", "/auto-import:no", "/lldmingw", "input.obj"], Some(false)),
    ] {
        let args = parse_as("lld-link", flags).unwrap();
        assert_eq!(args.pe.auto_import, expected, "{flags:?}");
    }
}

/// Every last-argument destination in the spelling inventories needs a
/// bad/good pair. Check both orders and a good but unrelated option,
/// including aliases and all four COFF prefixes when forwarded by MinGW.
#[test]
fn every_deferred_option_validates_only_the_winning_occurrence() {
    use crate::support::checked::checked;
    use bald_args_last_wins::{Grammar, slot};
    use std::collections::BTreeSet;
    let elf = [
        ("-Obad", "-O1"),
        ("--color-diagnostics=bad", "--color-diagnostics=never"),
        ("--compress-debug-sections=bad", "--compress-debug-sections=none"),
        ("--error-limit=bad", "--error-limit=20"),
        ("-hash-style=bad", "--hash-style=gnu"),
        ("--image-base=bad", "--image-base=0x400000"),
        ("--lto-CGObad", "--lto-CGO2"),
        ("--lto-Obad", "--lto-O2"),
        ("--lto-partitions=bad", "--lto-partitions=1"),
        ("--opt-remarks-hotness-threshold=bad", "--opt-remarks-hotness-threshold=12"),
        ("--orphan-handling=bad", "--orphan-handling=place"),
        ("--package-metadata=%", "--package-metadata={}"),
        ("--rsp-quoting=bad", "--rsp-quoting=windows"),
        ("--sort-section=bad", "-sort-section=name"),
        ("--target2=bad", "--target2=abs"),
        ("--thinlto-jobs=bad", "--thinlto-jobs=2"),
        ("--threads=bad", "--threads=2"),
        ("--time-trace-granularity=bad", "--time-trace-granularity=1"),
    ];
    let mingw = [
        // Bald also uses a numeric -O as an incremental-build hint.
        ("-Obad", "-O1"),
        ("--error-limit=bad", "--error-limit=1"),
        ("--file-alignment=bad", "--file-alignment=512"),
        ("--icf=bad", "--icf=none"),
        ("--image-base=bad", "--image-base=0x140000000"),
        ("--lto-CGObad", "--lto-CGO2"),
        ("--lto-Obad", "--lto-O2"),
        ("--section-alignment=bad", "--section-alignment=4096"),
        ("--subsystem=bad", "--subsystem=console"),
        ("--threads=bad", "--threads=1"),
    ];
    let coff = [
        ("--rsp-quoting=bad", "--rsp-quoting=windows"),
        ("/align:bad", "/align:4096"),
        ("/base:bad", "/base:0x140000000"),
        ("/filealign:bad", "/filealign:512"),
        ("/guard:bad", "/guard:no"),
        ("/lldemit:bad", "/lldemit:obj"),
        ("/lldltocachepolicy:bad", "/lldltocachepolicy:cache_size=20%"),
        ("/machine:bad", "/machine:x64"),
        ("/manifest:bad", "/manifest:no"),
        ("/manifestuac:bad", "/manifestuac:no"),
        ("/osversion:bad", "/osversion:6.3"),
        ("/pdbpagesize:bad", "/pdbpagesize:4096"),
        ("/subsystem:bad", "/subsystem:console"),
        ("/threads:bad", "/threads:2"),
        ("/timestamp:bad", "/brepro"),
        ("/version:bad", "/version:1.2"),
    ];
    let elf_inventory = include_str!("../../../bald-driver-options/tests/data/elf-option-effects.txt");
    let mingw_inventory = include_str!("../../../bald-driver-options/tests/data/mingw-option-effects.txt");
    let coff_inventory = include_str!("../../../bald-driver-options/tests/data/coff-option-effects.txt");
    for (grammar, inventory, pairs) in [
        (Grammar::ElfLld, elf_inventory, &elf[..]),
        (Grammar::MingwLld, mingw_inventory, &mingw[..]),
        (Grammar::Coff, coff_inventory, &coff[..]),
    ] {
        let registered: BTreeSet<_> = inventory
            .lines()
            .filter(|line| !line.starts_with('#'))
            .flat_map(str::split_whitespace)
            .filter_map(|word| slot(word, grammar))
            .collect();
        let tested: BTreeSet<_> = pairs.iter().map(|(bad, _)| slot(bad, grammar).unwrap()).collect();
        assert_eq!(registered, tested, "{grammar:?}");
        for (index, &(bad, good)) in pairs.iter().enumerate() {
            let unrelated = pairs[(index + 1) % pairs.len()].1;
            assert_eq!(slot(bad, grammar), slot(good, grammar));
            assert_ne!(slot(bad, grammar), slot(unrelated, grammar));
            for (first, last, ok) in [(bad, good, true), (good, bad, false), (bad, unrelated, false)] {
                let direct = match grammar {
                    Grammar::ElfLld => checked("ld.lld", &["a.o", first, last]),
                    Grammar::MingwLld => checked("ld.lld", &["-m", "i386pep", "a.obj", first, last]),
                    Grammar::Coff => checked("lld-link", &["a.obj", "/debug", first, last]),
                };
                assert_eq!(direct.is_ok(), ok, "{grammar:?} {first} {last}: {direct:?}");
                if first.starts_with('/')
                    && let Some(key) = last.strip_prefix('/')
                {
                    for prefix in ["/", "-", "/?", "-?"] {
                        let joined = format!("--Xlink={prefix}{key}");
                        let forwarded =
                            checked("ld.lld", &["-m", "i386pep", "a.obj", "--Xlink=/debug", "-Xlink", first, &joined]);
                        assert_eq!(forwarded.is_ok(), ok, "{first} {joined}: {forwarded:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn mingw_codegen_level_takes_only_its_joined_suffix() {
    let args = lld(&["-m", "i386pep", "--lto-CGO", "--lto-CGO02", "a.o"]);
    assert_eq!(args.pe.lto_tuning.codegen_level, Some(2));
    let args = lld(&["-m", "i386pep", "--lto-CGO", "2", "--lto-CGO1"]);
    assert_eq!(args.pe.lto_tuning.codegen_level, Some(1));
    assert!(matches!(&args.common.inputs[0].kind, bald_args_common::InputKind::File(name) if name == "2"));
    for flags in [&["--lto-CGO", "2"][..], &["--lto-CGO=2"], &["--lto-CGO1", "--lto-CGO"], &["--lto-CGO+2"]] {
        let mut argv = vec!["-m", "i386pep", "a.o"];
        argv.extend_from_slice(flags);
        let error = parse_as("ld.lld", &argv).err().unwrap().to_string();
        assert!(error.contains("invalid codegen optimization level"), "{flags:?} {error}");
    }
}

#[test]
fn separate_operands_cannot_select_output_modes_or_stop_parsing() {
    use bald_args_common::InputKind;
    for program in ["ld.bfd", "ld.lld"] {
        for [out, entry, dir, lib] in [["-o", "-e", "-L", "-l"], ["--output", "--entry", "--library-path", "--library"]]
        {
            let words = ["a.o", out, "-shared", entry, "-r", dir, "--", lib, "-no-pie", "-pie"];
            let args = parse_as(program, &words).unwrap();
            assert_eq!(args.common.output, PathBuf::from("-shared"));
            assert!(args.common.output_explicit);
            assert_eq!(args.common.entry.text(), "-r");
            assert!(args.common.lib_dirs.contains(&PathBuf::from("--")));
            assert!(matches!(&args.common.inputs[1].kind, InputKind::Lib(name) if name == "-no-pie"));
            assert_eq!(args.elf.output_kind, OutputKind::Pie);
            for (flag, label) in [(out, "-o"), (entry, "-e"), (dir, "-L"), (lib, "-l")] {
                let error = parse_as(program, &["a.o", flag]).err().expect("missing operand");
                assert!(
                    error.to_string().contains(&format!("{label} requires an argument")),
                    "{program} {flag}: {error}"
                );
            }
        }
    }
}

#[test]
fn only_visible_thread_counts_replace_a_deferred_error() {
    let args = lld(&["a.o", "--threads=bad", "--threads", "2"]);
    assert_eq!(args.common.threads, Some(2));
    for flag in ["-o", "-e", "-l", "-L"] {
        let words = ["a.o", "--threads=bad", flag, "--threads=2"];
        let err = parse_as("ld.lld", &words).err().expect("owned value cannot replace bad count");
        assert!(err.to_string().contains("got bad"), "{flag}: {err}");
    }
    let args = lld(&["a.o", "-o", "first", "--output", ""]);
    assert_eq!(args.common.output, PathBuf::from("a.out"));
    assert!(!args.common.output_explicit);
}
