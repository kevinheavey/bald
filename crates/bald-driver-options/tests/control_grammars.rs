use bald_driver_options::Driver;
use bald_driver_options::scan::{Options, chroot_args, controls_for_program, is_wasm_invocation};
use std::ffi::OsStr;

#[test]
fn early_controls_follow_the_mingw_operand_grammar() {
    for program in ["ld.lld", "x86_64-w64-mingw32-ld"] {
        for flag in ["--stack", "--file-alignment", "--output-def", "-subsystem"] {
            let args = ["-m", "i386pep", flag, "--chroot=literal", "--chroot=actual"];
            let controls =
                controls_for_program(Some(OsStr::new(program)), &args, false, |arg| arg.starts_with("--chroot="))
                    .collect::<Vec<_>>();
            assert_eq!(controls, ["--chroot=actual"], "{program} {flag}");
        }
    }
}

#[test]
fn an_emulation_operand_does_not_select_the_mingw_grammar() {
    let args = ["-o", "-mi386pep", "--color-diagnostics=always"];
    let controls = controls_for_program(Some(OsStr::new("ld")), &args, false, |arg| arg.starts_with("--color-"))
        .collect::<Vec<_>>();
    assert_eq!(controls, ["--color-diagnostics=always"]);
}

#[test]
fn native_compatibility_operands_cannot_select_another_driver() {
    for program in ["bald", "ld"] {
        for flag in [
            "--thread-count-initial",
            "-icf-iterations",
            "--time-trace-file",
            "--symbol-ordering-file",
            "-base-file",
            "-mllvm",
            "-opt-remarks-filename",
        ] {
            let program = Some(OsStr::new(program));
            assert!(!is_wasm_invocation(&[flag, "-mwasm32"], program), "{flag}");
            assert!(is_wasm_invocation(&[flag, "-mwasm32", "-mwasm32"], program), "{flag}");
            let roots = chroot_args(program, &[flag, "--chroot=literal", "--chroot=actual"]).collect::<Vec<_>>();
            assert_eq!(roots, ["--chroot=actual"], "{flag}");
        }
    }
}

#[test]
fn configured_gnu_pe_drivers_skip_their_one_dash_long_operands() {
    let program = Some(OsStr::new("x86_64-w64-mingw32-ld"));
    for option in ["-heap", "-output-def", "-file-alignment", "-out-implib"] {
        assert!(!is_wasm_invocation(&[option, "-mwasm32"], program), "{option}");
    }
    for program in ["bald", "ld"] {
        let args = ["-m", "i386pep", "-output-def", "-mwasm32"];
        assert!(!is_wasm_invocation(&args, Some(OsStr::new(program))), "{program}");
    }
}

#[test]
fn an_explicit_native_driver_cannot_be_replaced_by_a_wasm_emulation() {
    for program in ["ld.lld", "lld-link", "ld64.lld"] {
        for args in [&["-mwasm32"][..], &["-m", "wasm64"], &["-flavor", "wasm"]] {
            assert!(!is_wasm_invocation(args, Some(OsStr::new(program))), "{program} {args:?}");
        }
    }
    assert!(is_wasm_invocation(&["-mwasm32"], Some(OsStr::new("bald"))));
    assert!(is_wasm_invocation(&[], Some(OsStr::new("wasm-ld"))));
}

#[test]
fn gnu_optional_values_and_short_prefixes_keep_their_own_grammar() {
    for driver in [Driver::Gnu, Driver::GnuPe] {
        for flag in ["--threads", "-threads", "--shuffle-sections", "-shuffle-sections"] {
            let args = [flag, "--chroot=actual"];
            let tokens = Options::new(&args, driver).map(|(arg, _)| arg).collect::<Vec<_>>();
            assert_eq!(tokens, args, "{driver:?} {flag}");
        }
        let args = ["--time-trace-file=chosen", "--chroot=actual"];
        assert_eq!(Options::new(&args, driver).count(), 2);
    }
    let args = ["-heap", "--chroot=actual"];
    assert_eq!(Options::new(&args, Driver::Gnu).count(), 2, "GNU ELF reads -h eap");
    assert_eq!(Options::new(&args, Driver::GnuPe).count(), 1, "GNU PE reads -heap VALUE");
    let args = ["-debug", "--chroot=actual"];
    assert_eq!(Options::new(&args, Driver::Native).count(), 2, "native COFF -debug is a flag");
    let args = ["--ignore-auto-link-option", "--chroot=actual"];
    assert_eq!(Options::new(&args, Driver::Gnu).count(), 2, "Mach-O-only arities do not apply to GNU ELF");
}

#[test]
fn gnu_obsolete_architecture_short_option() {
    for driver in [Driver::Gnu, Driver::GnuPe, Driver::Native] {
        for arg in ["-A", "-Ai386:x86-64"] {
            assert!(bald_driver_options::validate(driver, arg).is_some());
        }
    }
    for arg in ["-A", "-Ai386:x86-64"] {
        assert!(bald_driver_options::validate(Driver::Elf, arg).is_none());
    }
}

#[test]
fn control_scans_skip_every_declared_operand() {
    for (driver, source) in [
        (Driver::Elf, include_str!("../src/elf.txt")),
        (Driver::Macho, include_str!("../src/macho.txt")),
        (Driver::Coff, include_str!("../src/coff.txt")),
        (Driver::Mingw, include_str!("../src/mingw.txt")),
        (Driver::Native, include_str!("../src/native.txt")),
        (Driver::Gnu, include_str!("../src/native.txt")),
        (Driver::GnuPe, include_str!("../src/native.txt")),
    ] {
        for (kind, name) in source.lines().filter(|row| !row.starts_with('#')).map(|row| row.split_once(' ').unwrap()) {
            let count = match kind.parse::<u8>().unwrap() {
                0 if driver == Driver::Macho && name == "-source_version" => 1,
                1 if driver == Driver::Gnu && name == "--export" => 0, // --export-dynamic
                1 | 3 => 1,
                n @ 6..=8 => usize::from(n - 4),
                _ => 0,
            };
            let mut args = vec![name];
            args.extend(std::iter::repeat_n("--chroot=literal", count));
            args.push("--chroot=actual");
            let mut options = bald_driver_options::scan::Options::new(&args, driver);
            let (flag, values) = options.next().unwrap();
            assert_eq!(flag, name);
            assert_eq!(values.len(), count, "{driver:?} {name}");
            assert_eq!(options.next().unwrap().0, "--chroot=actual", "{driver:?} {name}");
        }
    }
}

#[test]
fn warning_controls_ignore_operands_and_literal_inputs() {
    use bald_driver_options::scan::warning_controls;
    for driver in [Driver::Native, Driver::Elf] {
        assert_eq!(warning_controls(&["-o", "--fatal-warnings"], driver, true), (None, false));
        assert_eq!(
            warning_controls(&["--fatal-warnings", "-o", "--no-fatal-warnings"], driver, true),
            (Some(true), false)
        );
        assert_eq!(warning_controls(&["--", "--fatal-warnings", "--no-warnings"], driver, true), (None, false));
        assert_eq!(warning_controls(&["-o", "--", "--fatal-warnings"], driver, true), (Some(true), false));
        assert_eq!(warning_controls(&["-o", "--no-warnings"], driver, true), (None, false));
        assert_eq!(warning_controls(&["--no-warnings"], driver, true), (None, true));
    }
    assert_eq!(warning_controls(&["--fatal-warnings", "--no-warnings"], Driver::Gnu, false), (None, false));
    assert_eq!(warning_controls(&["--no-warnings"], Driver::Coff, false), (None, false));
    assert_eq!(warning_controls(&["-fatal_warnings", "-w"], Driver::Macho, false), (Some(true), false));
    for wx in ["/WX", "/?wX", "-?WX"] {
        assert_eq!(warning_controls(&[wx], Driver::Coff, false), (Some(true), false));
        assert_eq!(warning_controls(&["/WX:no", "--lto-library", wx], Driver::Coff, false), (Some(false), false));
    }
}

#[test]
fn warning_controls_keep_suppression_when_the_fatal_setting_changes() {
    use bald_driver_options::scan::warning_controls;

    let quiet = ["--no-warnings", "--fatal-warnings", "--no-fatal-warnings"];
    assert_eq!(warning_controls(&quiet, Driver::Elf, true), (Some(false), true));
    let fatal = ["--no-fatal-warnings", "-w", "--fatal-warnings"];
    assert_eq!(warning_controls(&fatal, Driver::Elf, true), (Some(true), true));
    assert_eq!(warning_controls(&["-w", "-fatal_warnings"], Driver::Macho, false), (Some(true), false));
    let coff = ["/WX", "-?wX:no", "--lto-library", "/WX", "--", "/WX"];
    assert_eq!(warning_controls(&coff, Driver::Coff, false), (Some(false), false));
}
