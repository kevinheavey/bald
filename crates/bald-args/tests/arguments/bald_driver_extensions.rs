use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_args_types::Args;
use std::ffi::OsStr;
use std::ops::ControlFlow;
use std::path::Path;

fn parse<'a>(program: &str, flags: &[&'a str]) -> Args<'a> {
    let target = if program == "ld64.lld" { &["-arch", "x86_64"][..] } else { &[] };
    let ControlFlow::Continue(args) = bald_test_support_par::par(|par| {
        parse_with_diagnostics_and_program(
            par,
            &Diagnostics::default(),
            flags.iter().copied().chain(target.iter().copied()).chain(["input.o"]),
            Some(OsStr::new(program)),
        )
    })
    .unwrap() else {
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
        let error = bald_test_support_par::par(|par| {
            parse_with_diagnostics_and_program(
                par,
                &Diagnostics::default(),
                ["--incremental-full", "input.o"].into_iter(),
                Some(OsStr::new(program)),
            )
        })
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
            assert!(
                bald_test_support_par::par(|par| parse_with_diagnostics_and_program(
                    par,
                    &Diagnostics::default(),
                    [flag, "input.o"].into_iter(),
                    Some(OsStr::new(program)),
                ))
                .is_err(),
                "{program} {flag}"
            );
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
    assert!(
        bald_test_support_par::par(|par| parse_with_diagnostics_and_program(
            par,
            &Diagnostics::default(),
            ["-arch", "x86_64", "--spare-program-headers=4", "input.o"].into_iter(),
            Some(OsStr::new("ld64.lld")),
        ))
        .is_err()
    );
    assert!(
        bald_test_support_par::par(|par| parse_with_diagnostics_and_program(
            par,
            &Diagnostics::default(),
            ["-dylib", "input.o"].into_iter(),
            Some(OsStr::new("ld.lld")),
        ))
        .is_err()
    );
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
