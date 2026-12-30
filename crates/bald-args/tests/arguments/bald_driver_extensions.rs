use bald_args_types::Args;
use std::ops::ControlFlow;
use std::path::Path;

fn parse<'a>(program: &str, flags: &[&'a str]) -> Args<'a> {
    let target = if program == "ld64.lld" { &["-arch", "x86_64"][..] } else { &[] };
    let ControlFlow::Continue(args) =
        crate::support::driver(program, flags.iter().copied().chain(target.iter().copied()).chain(["input.o"]))
            .unwrap()
    else {
        panic!("unexpected print request")
    };
    args
}

#[test]
fn documented_process_and_lto_controls_keep_the_selected_driver() {
    for program in ["ld.lld", "ld64.lld", "lld-link"] {
        let args = parse(
            program,
            &[
                "--no-fork",
                "--threads=1",
                "--stats",
                "--quick-exit",
                "--no-quick-exit",
                "--detach",
                "--no-detach",
                "--repro",
                "--lto-adapter=worker",
                "--lto-O2",
                "--reproduce=link.tar",
            ],
        );
        assert!(args.common.stats);
        assert!(!args.common.quick_exit);
        assert_eq!(args.common.reproduce.as_deref(), Some(Path::new("link.tar")));
        assert!(args.common.llvm_options.iter().any(|option| option == "-O2"));
        assert_eq!(args.macho.lto_adapter.as_deref(), Some(Path::new("worker")));
        assert_eq!(args.pe.lto_adapter.as_deref(), Some(Path::new("worker")));
        assert_eq!(args.pe.lld_link, program == "lld-link");
    }
}

#[test]
fn bald_controls_preserve_inferred_windows_defaults() {
    let windows = ["/entry:entry", "/subsystem:console", "/out:out.exe"];
    for flags in [
        vec!["--incremental"],
        vec!["--no-incremental"],
        vec!["--stats"],
        vec!["--cache=0"],
        vec!["--threads=1"],
        vec!["--no-threads"],
        vec!["--quick-exit"],
        vec!["--no-quick-exit"],
        vec!["--detach"],
        vec!["--no-detach"],
        vec!["--repro"],
        vec!["--reproduce=report.tar"],
        vec!["--dependency-file=out.d"],
        vec!["--time-trace=trace.json"],
        vec!["--time-trace-granularity=1"],
        vec!["--mmap-output-file"],
        vec!["--no-mmap-output-file"],
    ] {
        for program in ["bald", "bald-pe"] {
            for arguments in [[windows.as_slice(), &flags].concat(), [&flags, windows.as_slice()].concat()] {
                assert!(parse(program, &arguments).pe.lld_link, "{program} {arguments:?} changed Windows defaults");
            }
        }
    }
}

#[test]
fn thread_operands_work_with_each_native_driver() {
    for program in ["bald", "ld.bfd", "ld.lld", "ld64.lld", "lld-link", "x86_64-w64-mingw32-ld"] {
        for flags in [vec!["--threads", "2"], vec!["--threads=2"]] {
            assert_eq!(parse(program, &flags).common.threads, Some(2), "{program} {flags:?}");
        }
    }
}

#[test]
fn gold_full_incremental_mode_is_rejected_instead_of_disabling_incremental_linking() {
    for program in ["bald", "ld.gold", "ld.lld", "lld-link", "ld64.lld"] {
        let error = crate::support::driver(program, ["--incremental-full", "input.o"])
            .err()
            .expect("unsupported gold mode was accepted");
        assert!(error.to_string().contains("not supported"), "{program}: {error}");
        assert!(error.to_string().contains("use --incremental"), "{program}: {error}");
    }
}

#[test]
fn lto_runtime_override_does_not_depend_on_driver_or_argument_order() {
    for program in ["bald", "bald-macho", "bald-pe", "ld.lld", "ld64.lld", "lld-link"] {
        for flag in [vec!["--lto-library=runtime"], vec!["--lto-library", "runtime"]] {
            let args = parse(program, &flag);
            assert_eq!(args.macho.lto_library.as_deref(), Some(Path::new("runtime")), "{program}");
            assert_eq!(args.pe.lto_library.as_deref(), Some(Path::new("runtime")), "{program}");
        }
        for flag in ["--lto-library=", "--lto-adapter="] {
            assert!(crate::support::driver(program, [flag, "input.o"]).is_err(), "{program} {flag}");
        }
    }
    for flags in [["--lto-library=runtime", "-arch", "arm64"], ["-arch", "arm64", "--lto-library=runtime"]] {
        let args = parse("bald", &flags);
        assert_eq!(args.macho.lto_library.as_deref(), Some(Path::new("runtime")));
    }
}

#[test]
fn lld_native_layout_controls_preserve_their_effects() {
    let args = parse(
        "ld.lld",
        &[
            "--spare-program-headers=4",
            "--section-align=.text=0x1000",
            "--physical-image-base=0x200000",
            "--filler=90",
            "--reverse-sections",
            "--zero-to-bss",
            "--discard-section=.gone",
            "--no-discard-section=.gone",
            "--relocatable-merge-sections",
            "--separate-debug-file=out.debug",
            "--print-dependencies",
            "--print-symbol-counts=counts",
        ],
    );
    assert_eq!(args.elf.layout.spare_program_headers, Some(4));
    assert_eq!(args.elf.layout.control.physical_image_base, Some(0x200000));
    assert_eq!(args.elf.layout.control.section_align.len(), 1);
    assert_eq!(args.elf.diagnostics.separate_debug_file.as_deref(), Some(Path::new("out.debug")));
}

#[test]
fn elf_native_layout_controls_do_not_become_macho_options() {
    assert!(crate::support::driver("ld64.lld", ["-arch", "x86_64", "--spare-program-headers=4", "input.o"]).is_err());
    assert!(crate::support::driver("ld.lld", ["-dylib", "input.o"]).is_err());
}

#[test]
fn coff_ifc_inventory_covers_the_literal_disable_and_joined_map_operand() {
    let forms = include_str!("../../../bald-driver-options/tests/data/coff-option-effects.txt")
        .lines()
        .find_map(|line| line.strip_prefix("ifc-debug-records "))
        .unwrap()
        .split_whitespace()
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(forms, ["+/ifcmap:", "+/ifcdebugrecords", "+/ifcdebugrecords:no"].into_iter().collect());

    for (first, last, enabled) in
        [("/ifcdebugrecords", "/IFCDEBUGRECORDS:NO", false), ("/ifcdebugrecords:no", "/ifcdebugrecords", true)]
    {
        let args = parse("lld-link", &[first, "/ifcmap:records.ifcmap", last]);
        assert_eq!(args.pe.ifc_debug_records, enabled);
        assert_eq!(args.pe.ifc_maps.as_slice(), &[std::path::PathBuf::from("records.ifcmap")]);
    }
}

#[test]
fn ld64_profile_sort_and_rpath_warnings_default_on_and_follow_the_last_switch() {
    let defaults = parse("ld64.lld", &[]).macho;
    assert!(!defaults.no_call_graph_profile_sort);
    assert!(!defaults.no_warn_duplicate_rpath);
    let off = ["--no-call-graph-profile-sort", "--no-warn-duplicate-rpath"];
    let disabled = parse("ld64.lld", &off).macho;
    assert!(disabled.no_call_graph_profile_sort);
    assert!(disabled.no_warn_duplicate_rpath);
    let enabled = parse("ld64.lld", &[off[0], off[1], "--call-graph-profile-sort", "--warn-duplicate-rpath"]).macho;
    assert!(!enabled.no_call_graph_profile_sort);
    assert!(!enabled.no_warn_duplicate_rpath);
}

#[test]
fn lld_link_profile_sort_demangling_and_pseudo_relocations_default_on() {
    let defaults = parse("lld-link", &[]).pe;
    assert!(!defaults.no_call_graph_profile_sort);
    assert!(!defaults.no_demangle);
    assert!(!defaults.disable_runtime_pseudo_reloc);
    let disabled =
        parse("lld-link", &["/lldmingw", "/call-graph-profile-sort:no", "/demangle:no", "/runtime-pseudo-reloc:no"]).pe;
    assert!(disabled.no_call_graph_profile_sort);
    assert!(disabled.no_demangle);
    assert!(disabled.disable_runtime_pseudo_reloc);
}

#[test]
fn msvc_ltcg_modes_do_not_silently_substitute_ordinary_codegen() {
    let args = parse("lld-link", &["/LTCG:INCREMENTAL", "/ltcg:Status"]);
    assert!(args.pe.msvc_c2 && args.pe.msvc_incremental_codegen && args.pe.msvc_ltcg_status);
    let args = parse("lld-link", &["/ltcg:status", "/ltcg:incremental", "/ltcg:nostatus"]);
    assert!(args.pe.msvc_c2 && args.pe.msvc_incremental_codegen && !args.pe.msvc_ltcg_status);
    let args = parse("lld-link", &["/ltcg:incremental", "/ltcg:off", "/ltcg:status"]);
    assert!(args.pe.msvc_c2 && !args.pe.msvc_incremental_codegen && !args.pe.msvc_ltcg_off);
    for value in ["", "other"] {
        let mode = format!("/ltcg:{value}");
        assert!(crate::support::driver("lld-link", [mode.as_str(), "a.obj"]).is_err(), "{mode}");
    }
}

#[test]
fn msvc_ltcg_selects_direct_codegen_and_disables_relink_cache() {
    let tool = std::env::current_dir().unwrap().join("link.exe");
    for mode in ["/LTCG", "/ltcg:incremental"] {
        let modern = format!("--msvc-c2-bc26={}", tool.display());
        let explicit = parse("lld-link", &[mode, &modern, "--cache=state"]);
        assert!(explicit.pe.msvc_c2 && explicit.pe.msvc_bc26);
        assert_eq!(explicit.common.cache.as_deref(), Some("state"));
        assert!(parse("lld-link", &[&modern, mode, "--cache=0"]).pe.msvc_cache_disabled);
        let automatic = parse("lld-link", &[mode]);
        assert!(automatic.pe.msvc_c2);
        assert!(automatic.pe.msvc_ltcg.is_none());
        assert_eq!(automatic.common.cache.as_deref(), Some("0"));
    }
    let disabled = parse("lld-link", &["/ltcg", "/ltcg:off"]);
    assert!(!disabled.pe.msvc_c2 && disabled.pe.msvc_ltcg_off);
    assert!(!parse("lld-link", &["/ltcg:off", "/ltcg"]).pe.msvc_ltcg_off);
    assert!(!parse("lld-link", &[]).pe.msvc_ltcg_off);
    let fallback = format!("--msvc-ltcg=pgd-fallback:{}", tool.display());
    for mode in ["/useprofile", "/genprofile"] {
        let parsed = parse("lld-link", &[mode, &fallback]);
        assert!(parsed.pe.msvc_c2 && parsed.pe.msvc_ltcg.is_none());
        assert_eq!(parsed.pe.msvc_pgd_link.as_deref(), Some(tool.as_path()));
    }
    let flag = format!("--msvc-ltcg={}", tool.display());
    assert!(!parse("lld-link", &[&flag, "/ltcg"]).pe.msvc_c2);
    for flags in [[&*flag, "--cache=staged"], ["--cache=staged", &*flag]] {
        let parsed = parse("lld-link", &flags);
        assert_eq!(parsed.common.cache.as_deref(), Some("0"));
        assert_eq!(parsed.pe.msvc_link_cache.as_deref(), Some("staged"));
    }
    let args = parse("lld-link", &[&flag]);
    assert_eq!(args.pe.msvc_ltcg.as_deref(), Some(tool.as_path()));
    assert_eq!(args.common.cache.as_deref(), Some("0"));
    assert!(!args.pe.msvc_c2);
    let direct = format!("--msvc-c2={}", tool.display());
    let args = parse("lld-link", &[&direct]);
    assert!(args.pe.msvc_c2);
    assert!(!args.pe.msvc_incremental_codegen);
    let requested = parse("lld-link", &["/LTCG:INCREMENTAL", &direct, "/incremental:no"]);
    assert!(requested.pe.msvc_incremental_codegen);
    let outputs = |flags: &[&str]| parse("lld-link", flags).pe.ltcg_outputs("app.exe".as_ref());
    assert_eq!(outputs(&["/ltcg:incremental"]), Some(("app.iobj".into(), Some("app.ipdb".into()))));
    for (name, db) in [("state.IOBJ", "state.ipdb"), ("state.a", "state.a.ipdb"), ("x", "x.ipdb")] {
        let arg = format!("/LTCGOUT:{name}");
        assert_eq!(outputs(&[&arg, "/ltcg:incremental"]), Some((name.into(), Some(db.into()))));
        assert_eq!(outputs(&["/ltcg", &arg]), Some((name.into(), None)));
        assert_eq!(outputs(&["/ltcg:off", &arg]), None);
    }
    assert_eq!(requested.common.cache.as_deref(), Some("0"));
    assert!(!parse("lld-link", &[&direct, "/ltcg:incremental", "/ltcg"]).pe.msvc_incremental_codegen);
    assert_eq!(args.common.cache.as_deref(), Some("0"));
    for flags in [
        vec!["--msvc-ltcg=link.exe"],
        vec![&fallback],
        vec!["/useprofile", &flag, &fallback],
        vec!["/useprofile", &fallback, &direct],
        vec!["/useprofile", "--msvc-ltcg=pgd-fallback:link.exe"],
        vec!["--msvc-c2=helper.exe"],
        vec![&flag, &flag],
        vec![&flag, &direct],
        vec![&flag, "/ltcg:off"],
        vec!["/ltcg:off", &direct],
        vec![&direct, "--cache=1"],
        vec![&flag, "--cache=1"],
    ] {
        assert!(crate::support::driver("lld-link", flags.into_iter().chain(["a.obj"])).is_err());
    }
}

#[test]
fn automatic_msvc_preserves_named_compiler_cache_in_both_orders() {
    for mode in ["/ltcg", "/ltcg:incremental", "/useprofile", "/genprofile"] {
        for flags in [[mode, "--cache=build/state"], ["--cache=build/state", mode]] {
            let args = parse("lld-link", &flags);
            assert!(args.pe.msvc_c2 && !args.pe.msvc_cache_disabled);
            assert_eq!(args.common.cache.as_deref(), Some("build/state"));
        }
        assert!(crate::support::driver("lld-link", [mode, "--cache=build/state", "--cache=0", "main.obj"]).is_err());
    }
}

#[test]
fn automatic_msvc_profiles_disable_image_replay_and_preserve_explicit_cache_opt_out() {
    assert!(parse("lld-link", &["/USEPROFILE", "--cache=0"]).pe.msvc_cache_disabled);
    for (option, mode) in [
        ("/GENPROFILE", b'i'),
        ("/fastgenprofile", b'f'),
        ("/USEPROFILE", b'o'),
        ("/LTCG:PGI", b'i'),
        ("/ltcg:pginstrument", b'i'),
        ("/ltcg:pgo", b'o'),
        ("/ltcg:pgoptimize", b'o'),
        ("/ltcg:pgu", b'u'),
        ("/ltcg:pgupdate", b'u'),
        ("/useprofile:aggressive", b'a'),
    ] {
        let args = parse("lld-link", &[option, "/PGD:Training Data.pgd"]);
        assert_eq!(args.common.cache.as_deref(), Some("0"));
        assert!(args.pe.msvc_c2);
        assert!(!args.pe.msvc_cache_disabled);
        assert_eq!(
            args.pe.direct_profile(Path::new("demo.exe")).map(|(opt, path)| (opt.mode.tag(), path)),
            Some((mode, "Training Data.pgd".into()))
        );
        let plain = parse("lld-link", &["/LTCG", option]);
        assert_eq!(
            plain.pe.direct_profile(Path::new("demo.exe")).map(|(opt, path)| (opt.mode.tag(), path)),
            Some((mode, "demo.pgd".into()))
        );
    }
}

#[test]
fn profile_guided_msvc_links_select_only_capable_backends() {
    let tool = std::env::current_dir().unwrap().join("link.exe");
    let backend = format!("--msvc-ltcg={}", tool.display());
    let direct = format!("--msvc-c2={}", tool.display());
    for mode in
        ["/GENPROFILE", "/FastGenProfile:pgd=Data.PGD", "/useprofile", "/LTCG:PGI", "/ltcg:pgoptimize", "/ltcg:pgu"]
    {
        let args = parse("lld-link", &[mode, &backend, "/PGD:Data.PGD"]);
        assert!(args.pe.msvc_profile.is_some() && args.pe.msvc_pgd.is_some() && !args.pe.msvc_c2);
        assert_eq!(args.common.cache.as_deref(), Some("0"));
        assert!(parse("lld-link", &[&direct, mode, "a.obj"]).pe.direct_profile(Path::new("a.exe")).is_some());
        assert!(parse("lld-link", &["/ltcg", mode]).pe.msvc_c2);
    }
    for bad in ["/ltcg:off", "/pgd:", "/useprofile", "/genprofile:exact"] {
        assert!(crate::support::driver("lld-link", [bad, "/genprofile", "a.obj"]).is_err());
    }
    for mode in ["/USEPROFILE", "/USEPROFILE:AGGRESSIVE", "/LTCG:PGO", "/LTCG:PGUPDATE"] {
        let args = parse("lld-link", &[&backend, "/ltcg:incremental", mode]);
        assert!(args.pe.msvc_incremental_codegen && args.pe.msvc_profile.is_some());
        let args = parse("lld-link", &[mode, "/ltcg:incremental"]);
        assert!(args.pe.incremental_c2() && args.pe.msvc_c2);
    }
    for bad in ["/ltcg:off", "/pgd:"] {
        assert!(crate::support::driver("lld-link", [backend.as_str(), bad, "/genprofile", "a.obj"]).is_err());
    }
}

#[test]
fn direct_profile_requires_unambiguous_modes_and_database_names() {
    for flags in [
        ["/genprofile:PGD=one.pgd", "/PGD:two.pgd"],
        ["/PGD:one.pgd", "/USEPROFILE:pgd=two.pgd"],
        ["/genprofile", "/ltcg:pgi"],
        ["/ltcg:pgupdate", "/fastgenprofile"],
        ["/ltcg:off", "/useprofile:aggressive"],
        ["/ltcg", "/GENPROFILE:future=on"],
    ] {
        assert!(crate::support::driver("lld-link", flags.into_iter().chain(["a.obj"])).is_err());
    }
    let backend = format!("--msvc-ltcg={}", std::env::current_dir().unwrap().join("link.exe").display());
    for flags in [[backend.as_str(), "/GENPROFILE:future=on"], ["/GENPROFILE:future=on", &backend]] {
        assert!(!parse("lld-link", &flags).pe.msvc_c2);
    }
}

#[test]
fn incremental_instrumentation_falls_back_to_full_codegen() {
    for mode in ["/GENPROFILE", "/FASTGENPROFILE", "/LTCG:PGI"] {
        for flags in [[mode, "/ltcg:incremental"], ["/ltcg:incremental", mode]] {
            let args = parse("lld-link", &flags);
            assert!(args.pe.msvc_incremental_codegen && !args.pe.incremental_c2());
            assert!(args.pe.ltcg_outputs(Path::new("app.exe")).is_none());
            let args = parse("lld-link", &[flags[0], flags[1], "/ltcgout:my.iobj"]);
            assert_eq!(args.pe.ltcg_outputs(Path::new("app.exe")), Some(("my.iobj".into(), None)));
        }
    }
}
