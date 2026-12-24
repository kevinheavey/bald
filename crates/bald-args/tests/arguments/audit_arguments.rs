use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_args_types::Args;
use bald_elf_types::Arch;
use std::ffi::OsStr;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};

fn parsed<'a>(program: &str, argv: impl Iterator<Item = &'a str> + Send) -> ControlFlow<String, Args<'a>> {
    crate::support::driver(program, argv).unwrap()
}
fn args<'a>(program: &str, argv: &'a [&'a str]) -> Args<'a> {
    let ControlFlow::Continue(args) = parsed(program, argv.iter().copied()) else { panic!("unexpected print") };
    args
}
fn printed(program: &str, argv: &[&str]) -> String {
    let ControlFlow::Break(text) = parsed(program, argv.iter().copied()) else { panic!("expected print") };
    text
}
#[test]
fn gnu_defaults_follow_user_dirs_and_sysroot_and_can_be_disabled() {
    let a = args("ld.bfd", &["-L/user", "--sysroot=/sdk", "a.o"]);
    assert_eq!(a.common.lib_dirs[0], Path::new("/user"));
    assert!(a.elf.linking.standard_library_dirs);
    assert_eq!(args("ld.bfd", &["-L/user", "-nostdlib", "a.o"]).common.lib_dirs, [PathBuf::from("/user")]);
    assert!(args("ld.lld", &["-L/user", "a.o"]).common.lib_dirs.iter().all(|p| p == Path::new("/user")));
    assert_eq!(
        args("ld.bfd", &["-L/user", "-Y", "P,/custom", "a.o"]).common.lib_dirs,
        [PathBuf::from("/user"), PathBuf::from("/custom")]
    );
}
#[test]
fn cross_programs_and_freebsd_emulations_select_complete_target_identity() {
    for (program, arch) in [("aarch64-linux-gnu-ld", Arch::Aarch64), ("riscv64-linux-gnu-ld.lld", Arch::Riscv64)] {
        assert_eq!(args(program, &["a.o"]).elf.optimization.emulation, Some(arch));
    }
    for (name, arch) in [
        ("elf_i386_fbsd", Arch::X86),
        ("elf_x86_64_fbsd", Arch::X86_64),
        ("elf32ppc_fbsd", Arch::Ppc32),
        ("elf64ppc_fbsd", Arch::Ppc64V1),
        ("elf64lppc_fbsd", Arch::Ppc64),
        ("elf_amd64", Arch::X86_64),
    ] {
        let options = ["-m", name, "a.o"];
        let a = args("ld.lld", &options);
        assert_eq!(a.elf.optimization.emulation, Some(arch));
        assert_eq!(a.elf.optimization.osabi, name.ends_with("_fbsd").then_some(9));
    }
    assert!(bald_args_spelling::names_ld_lld(OsStr::new("aarch64-linux-gnu-ld.lld")));
}
#[test]
fn prefixed_mingw_defaults_keep_pe_machine_and_information() {
    for (program, machine, format) in [
        ("i686-w64-mingw32-ld", 0x14c, "pei-i386"),
        ("x86_64-w64-mingw32-ld", 0x8664, "pei-x86-64"),
        ("aarch64-w64-mingw32-ld", 0xaa64, "pei-aarch64-little"),
    ] {
        assert_eq!(args(program, &["a.o"]).pe.machine, Some(machine));
        assert_eq!(printed(program, &["--print-output-format"]), format!("{format}\n"));
    }
    assert_eq!(printed("i686-w64-mingw32-ld", &["-r", "--print-output-format"]), "pe-i386\n");
    assert_eq!(args("i686-w64-mingw32-ld", &["-m", "i386pep", "a.o"]).pe.machine, Some(0x8664));
    let bare = args("arm-none-eabi-ld.bfd", &["a.o"]);
    assert!(bare.elf.optimization.arm.bare_metal);
    let bsd = args("x86_64-unknown-freebsd-ld.lld", &["a.o"]);
    assert_eq!(bsd.elf.optimization.emulation, Some(Arch::X86_64));
    assert_eq!(bsd.elf.optimization.osabi, Some(9));
}

#[test]
fn native_pe_output_probes_follow_the_machine_and_output_kind() {
    assert_eq!(printed("bald-pe", &["--print-output-format"]), "pei-x86-64\n");
    assert_eq!(printed("bald-pe", &["-r", "--print-output-format"]), "pe-x86-64\n");
    for (machine, image, object) in [
        ("x64", "pei-x86-64\n", "pe-x86-64\n"),
        ("x86", "pei-i386\n", "pe-i386\n"),
        ("arm64", "pei-aarch64-little\n", "pe-aarch64-little\n"),
    ] {
        let option = format!("/machine:{machine}");
        for program in ["bald", "bald-pe"] {
            for flags in [["--print-output-format", option.as_str()], [option.as_str(), "--print-output-format"]] {
                assert_eq!(printed(program, &flags), image);
                assert_eq!(printed(program, &["-r", flags[0], flags[1]]), object);
            }
        }
    }
}

#[test]
fn macho_output_probes_do_not_claim_an_elf_target() {
    for (program, flags) in [
        ("bald-macho", vec!["--print-output-format"]),
        ("bald", vec!["-arch", "x86_64", "--print-output-format"]),
        ("bald", vec!["--print-output-format", "-arch", "x86_64"]),
    ] {
        let error = crate::support::driver(program, flags).err().expect("Mach-O probe returned an ELF format");
        assert!(error.to_string().contains("only available for ELF and PE/COFF"), "{error}");
    }
}

#[test]
fn native_non_elf_verbose_probes_do_not_return_an_elf_default_script() {
    for program in ["bald-pe", "bald-macho"] {
        let error = crate::support::driver(program, ["--verbose"])
            .err()
            .expect("non-ELF frontend returned an ELF default script");
        assert!(error.to_string().contains("no input files"), "{error}");
    }
}

#[test]
fn info_waits_for_the_selected_emulation_and_uses_recognisable_versions() {
    for options in [["--print-output-format", "-m", "elf_i386"], ["-m", "elf_i386", "--print-output-format"]] {
        assert_eq!(printed("ld.bfd", &options), "elf32-i386\n");
    }
    assert_eq!(printed("ld.bfd", &["--print-output-format", "--oformat=elf32-i386"]), "elf32-i386\n");
    assert!(printed("ld.bfd", &["--version"]).starts_with("GNU ld "));
    assert!(printed("ld.lld", &["--version"]).contains(" LLD 23.1.1 "));
    // Plain `ld` links with LLD semantics, so it must not claim to be GNU ld.
    for program in ["ld", "bald", "x86_64-linux-gnu-ld"] {
        let banner = printed(program, &["--version"]);
        assert!(
            banner.contains(" LLD 23.1.1 ") && banner.contains("compatible with GNU linkers"),
            "{program}: {banner}"
        );
    }
    assert!(printed("x86_64-linux-gnu-ld.bfd", &["--version"]).starts_with("GNU ld "));
    let verbose = printed("ld.bfd", &["-m", "elf_i386", "--verbose"]);
    assert!(verbose.contains("OUTPUT_FORMAT(\"elf32-i386\")"));
    assert!(verbose.contains("SEARCH_DIR(\"=/usr/lib\")"));
    let script = verbose.split("==================================================\n").nth(1).unwrap();
    bald_script::parse(script).unwrap();
}

#[test]
fn gnu_version_probes_agree_on_the_binutils_version() {
    for program in ["ld.bfd", "x86_64-pc-linux-gnu-ld.bfd"] {
        for flag in ["-v", "-V", "--version"] {
            let banner = printed(program, &[flag]);
            let line = banner.lines().next().unwrap();
            // Gentoo's glibc ebuild extracts the first number. Linux reads the last word.
            let first = line.trim_start_matches(|c: char| !c.is_ascii_digit());
            let first = first.split(|c: char| !c.is_ascii_digit() && c != '.').next().unwrap();
            assert_eq!(first, "2.44", "{program} {flag}: {line}");
            assert_eq!(line.split_ascii_whitespace().next_back(), Some(first), "{line}");
            assert!(line.starts_with("GNU ld ") && line.contains("bald-"), "{line}");
        }
    }
}

#[test]
fn gnu_emulation_diagnostics_use_the_last_visible_selector_before_information_requests() {
    let version = printed("ld.bfd", &["--version"]);
    for words in [
        &["-m", "wrong", "-melf_x86_64", "--version"][..],
        &["--version", "-melf_x86_64", "-o", "-mwrong"],
        &["--version", "-m486", "-mips64r6"],
        &["--version", "-map", "output.map"],
        &["-map-w", "--version"],
    ] {
        let outcome = crate::support::driver("ld.bfd", words.iter().copied())
            .unwrap_or_else(|error| panic!("{words:?}: {error}"));
        let ControlFlow::Break(text) = outcome else { panic!("{words:?} did not print the version") };
        assert_eq!(text, version, "{words:?}");
    }
    for (words, diagnostic) in [
        (&["--version", "-mwrong"][..], "unsupported emulation wrong"),
        (&["--version", "-m"][..], "-m requires an argument"),
        (&["-mwrong", "-o", "-melf_x86_64", "--version"][..], "unsupported emulation wrong"),
        (&["--version", "-m", "ips64r6"][..], "unsupported emulation ips64r6"),
    ] {
        let error = crate::support::driver("ld.bfd", words.iter().copied())
            .err()
            .expect("invalid emulation must precede the version banner");
        assert!(error.to_string().contains(diagnostic), "{words:?}: {error}");
    }
}
#[test]
fn lld_information_requests_precede_conflicting_elf_output_modes() {
    for program in ["ld.lld", "bald"] {
        for (request, control) in [("--help", "--help"), ("--version", "--version"), ("-v", "--version")] {
            let expected = printed(program, &[control]);
            assert_eq!(printed(program, &[request, "-shared", "-pie"]), expected);
            assert_eq!(printed(program, &["-pie", request, "-shared"]), expected);
            if request != "-v" {
                assert_eq!(printed(program, &["-shared", "-pie", "missing.o", request]), expected);
            }
        }
        let error = crate::support::driver(program, ["-shared", "-pie", "entry.o"])
            .err()
            .expect("conflicting modes reached the linker");
        assert_eq!(error.to_string(), "-shared and -pie may not be used together");
    }
}
#[test]
fn help_documents_options_and_preserves_gnu_abbreviations() {
    let help = printed("ld.bfd", &["--help"]);
    let detailed_help = printed("bald", &["--help-all"]);
    // libtool looks for an ELF target in the supported-targets line of ld --help.
    assert!(help.contains(": supported targets: elf64-x86-64"), "{help}");
    let summary = printed("bald", &["--help"]);
    assert!(summary.contains(": supported targets: elf64-x86-64"), "{summary}");
    assert!(summary.contains("no-whole-archive"), "{summary}");
    assert!(summary.contains("--help-all"));
    assert!(summary.lines().count() < 40, "{summary}");
    assert_eq!(help, detailed_help);
    for option in [
        "--build-id",
        "--sysroot",
        "--as-needed",
        "--eh-frame-hdr",
        "--no-whole-archive",
        "--plugin",
        "--compress-debug-sections",
        "--push-state",
        "--enable-new-dtags",
        "--dependency-file",
    ] {
        assert!(help.lines().any(|line| line.trim_start().starts_with(option)), "{option}");
    }
    assert!(!help.contains("\n  --lto-\n"));
    assert!(!help.contains("--incremental-record"));
    let a = args(
        "ld.bfd",
        &[
            "--whole-arch",
            "--export-dyn",
            "--gc-sec",
            "--as-need",
            "--no-as-need",
            "--hash-st=gnu",
            "--build=sha1",
            "--allow-shlib",
            "--start-gr",
            "a.o",
            "--end-gr",
            "--outp=chosen",
        ],
    );
    assert!(a.common.inputs[0].whole_archive);
    assert!(a.elf.layout.gc_sections);
    assert!(a.elf.linking.export_dynamic);
    assert_eq!(a.common.output, Path::new("chosen"));
    assert!(bald_args_spelling::gnu_abbreviation("--dyn").is_err());
    assert!(crate::support::driver("ld.lld", ["--gc-sec", "a.o"]).is_err());
}
#[test]
fn map_substitutes_only_first_percent_and_empty_sysroot_preserves_absolute_paths() {
    assert_eq!(
        args("ld.bfd", &["-o", "chosen", "-Map=prefix-%.%.map", "a.o"]).common.map_file,
        Some(PathBuf::from("prefix-chosen.%.map"))
    );
    assert_eq!(args("ld.lld", &["-o", "chosen", "-Map=%.map", "a.o"]).common.map_file, Some(PathBuf::from("%.map")));
    // GNU ld's PE emulations substitute it too, the default `a.exe` included.
    assert_eq!(
        args("ld.bfd", &["-m", "i386pep", "-o", "chosen.exe", "-Map=prefix-%.map", "a.o"]).common.map_file,
        Some(PathBuf::from("prefix-chosen.exe.map"))
    );
    assert_eq!(
        args("ld.bfd", &["-m", "i386pe", "-Map=%.map", "a.o"]).common.map_file,
        Some(PathBuf::from("a.exe.map"))
    );
    assert_eq!(
        args("ld.lld", &["-m", "i386pep", "-o", "chosen.exe", "-Map=%.map", "a.o"]).common.map_file,
        Some(PathBuf::from("%.map"))
    );
    for mode in ["ld.bfd", "ld.lld"] {
        assert!(
            args(mode, &["-nostdlib", "--sysroot=", "-L=/absolute", "a.o"])
                .common
                .lib_dirs
                .iter()
                .all(|p| p == Path::new("/absolute"))
        );
    }
}

/// Configure scripts search `ld --help` for an option before they use it, as
/// Limine does for `--fix-cortex-a53-843419`.
#[test]
fn help_lists_further_options_that_both_drivers_accept() {
    let help = printed("ld.lld", &["--help"]);
    let (_, listed) = help.split_once("Other supported options:\n").unwrap();
    let (listed, _) = listed.split_once("\n\n").unwrap();
    let options: Vec<&str> = listed.split_whitespace().collect();
    for wanted in ["--fix-cortex-a53-843419", "--orphan-handling=<value>", "--start-group"] {
        assert!(options.contains(&wanted), "{wanted}");
    }
    for option in options {
        let name = option.trim_end_matches("[=<value>]").trim_end_matches("=<value>");
        let word = if option.contains('=') { format!("{name}=1") } else { name.to_string() };
        for program in ["ld.lld", "ld.bfd"] {
            // `1` is not a valid value of every option; only its name matters.
            let Err(error) = crate::support::driver(program, [word.as_str(), "a.o"]) else { continue };
            let error = error.to_string();
            for refusal in ["unknown argument", "unknown flag", "unknown option", "unrecognized", "not implemented"] {
                assert!(!error.contains(refusal), "{program} {word}: {error}");
            }
        }
    }
}

#[test]
fn lld_reports_active_output_conflicts_in_driver_order_with_the_winning_limit() {
    for program in ["ld.lld", "bald"] {
        let report = |words: &[&str]| {
            crate::support::driver(program, words.iter().copied())
                .err()
                .expect("incompatible ELF output requests reached the linker")
                .to_string()
        };
        assert_eq!(
            report(&["-pie", "-F", "x", "-r", "-f", "y", "input.o"]),
            "-F may not be used without -shared\n-f may not be used without -shared\n-r and -pie may not be used together"
        );
        assert_eq!(
            report(&["-pie", "-shared", "-r", "--error-limit=1", "--error-limit=2", "--no-export-dynamic", "input.o"]),
            "-shared and -pie may not be used together\n-r and -shared may not be used together\ntoo many errors emitted, stopping now (use --error-limit=0 to see all errors)"
        );
        assert_eq!(
            report(&[
                "-r",
                "--icf=all",
                "--gdb-index",
                "--icf=none",
                "-shared",
                "--no-gdb-index",
                "--no-export-dynamic",
                "input.o"
            ]),
            "-r and -shared may not be used together\n-r and --export-dynamic may not be used together"
        );
    }
}

#[test]
fn an_lld_link_needs_inputs_before_reporting_elf_output_conflicts() {
    for program in ["ld.lld", "bald"] {
        let flags = ["-shared", "-pie", "-r", "--error-limit=1"];
        let error = bald_test_support_par::par(|par| {
            bald_args::parse_link(
                par,
                &Diagnostics::default(),
                flags.into_iter(),
                Some(OsStr::new(program)),
                Default::default(),
                &mut None.into(),
                false,
            )
        })
        .err()
        .expect("empty link succeeded");
        assert_eq!(error.to_string(), "no input files");
        let options = crate::support::driver(program, flags).err().expect("incompatible output options were accepted");
        assert!(options.to_string().starts_with("-shared and -pie may not be used together\n"));
    }
}

#[test]
fn continuing_elf_version_stays_with_the_rejected_link() {
    for program in ["ld.lld", "bald"] {
        let name = Some(OsStr::new(program));
        let version = printed(program, &["--version"]);
        for flags in [["-V", "-r", "-E"], ["-pie", "-v", "-r"], ["--section-start=.x=q", "-r", "--version"]] {
            let mut link = None.into();
            let error = bald_test_support_par::par(|par| {
                bald_args::parse_link(
                    par,
                    &Diagnostics::default(),
                    flags.into_iter().chain(["input.o"]),
                    name,
                    Default::default(),
                    &mut link,
                    false,
                )
            });
            assert!(error.is_err(), "{flags:?}");
            assert_eq!(link.version_banner.as_ref(), Some(&version), "{program} {flags:?}");
        }
    }
}

#[test]
fn elf_short_version_finishes_with_only_library_or_script_operands() {
    let dir = tempfile::tempdir().unwrap();
    let script = dir.path().join("inputs.ld");
    std::fs::write(&script, "INPUT(hidden.o)").unwrap();
    for program in ["bald", "ld.lld"] {
        let version = printed(program, &["--version"]);
        for inputs in [&["-lmissing"][..], &["-T", script.to_str().unwrap()]] {
            for short in ["-v", "-V"] {
                let mut link = None.into();
                let (reply, probe) = bald_test_support_par::par(|par| {
                    bald_args::parse_link(
                        par,
                        &Diagnostics::default(),
                        [short, "-pie", "-r"].into_iter().chain(inputs.iter().copied()),
                        Some(OsStr::new(program)),
                        Default::default(),
                        &mut link,
                        false,
                    )
                })
                .unwrap();
                assert!(matches!(reply, ControlFlow::Break(text) if text == version));
                assert_eq!(probe, program == "bald");
            }
        }
    }
}

#[test]
fn late_script_directories_remain_positional_in_the_returned_native_arguments() {
    let dir = tempfile::tempdir().unwrap();
    let location = dir.path().to_str().unwrap();
    let leaf = "bald-late-script-directories.ld";
    std::fs::write(dir.path().join(leaf), "INCLUDE late-nested.ld\n").unwrap();
    std::fs::write(dir.path().join("late-nested.ld"), "SEARCH_DIR(script-dir)\n").unwrap();
    let words = ["-Learly", "-T", leaf, "-L", location, "-L", location, "a.o"];
    for program in ["bald", "ld"] {
        let parsed = args(program, &words);
        assert_eq!(parsed.common.lib_dirs, ["early", location, location].map(PathBuf::from));
        assert_eq!(parsed.elf.script.search_dirs, [PathBuf::from("script-dir")]);
    }
    assert!(
        bald_test_support_par::par(|par| parse_with_diagnostics_and_program(
            par,
            &Diagnostics::default(),
            words.into_iter(),
            Some("ld.bfd".as_ref())
        ))
        .is_err()
    );
}
