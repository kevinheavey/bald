//! The checked-in linker option tables are an independent arity oracle for
//! the generated recognizers and the early consumers of their results.
use bald_driver_options::{
    Driver, ProgramDriver,
    scan::{Options, chroot_args_with_driver, controls, lld_library_paths, response_options, warning_controls},
};
use std::ffi::OsStr;

#[test]
fn each_llvm_spelling_owns_its_values_in_every_early_scan() {
    for (driver, program, schema) in [
        (Driver::Elf, "ld.lld", include_str!("../src/elf.txt")),
        (Driver::Macho, "ld64.lld", include_str!("../src/macho.txt")),
        (Driver::Coff, "lld-link", include_str!("../src/coff.txt")),
        (Driver::Mingw, "ld.lld", include_str!("../src/mingw.txt")),
    ] {
        for row in schema.lines().filter(|row| !row.starts_with('#')) {
            let (kind, name) = row.split_once(' ').unwrap();
            let count = match kind {
                "0" if driver == Driver::Macho && name == "-source_version" => 1, // Apple ld64
                "0" | "2" => 0,
                "1" | "3" => 1,
                "6" => 2,
                "7" => 3,
                "8" => 4,
                _ => panic!("unclassified arity {row}"),
            };
            let mut forms = vec![(name.to_owned(), count)];
            if matches!(kind, "2" | "3") {
                forms.push((format!("{name}suffix"), 0));
            }
            if driver == Driver::Coff {
                forms.push((name.to_ascii_uppercase(), count));
            }
            for (flag, owned) in forms {
                let poison = "--chroot=inside";
                let mut argv = vec![flag.as_str()];
                argv.extend(std::iter::repeat_n(poison, owned));
                argv.push("--chroot=outside");
                let mut parsed = Options::new(&argv, driver);
                let (_, values) = parsed.next().unwrap_or_else(|| panic!("{driver:?} {flag}"));
                assert_eq!(values.len(), owned, "{driver:?} {flag}");
                assert_eq!(parsed.next().unwrap().0, "--chroot=outside");
                let roots: Vec<_> =
                    chroot_args_with_driver(&argv, driver).filter(|word| word.starts_with("--chroot=")).collect();
                assert_eq!(
                    roots.contains(&poison),
                    matches!(flag.as_str(), "--chroot" | "-chroot"),
                    "{driver:?} {flag}"
                );
                assert!(roots.contains(&"--chroot=outside"));
                assert!(!controls(&argv, || driver, |word| word == poison).any(|_| true), "{driver:?} {flag}");
                for available in 0..owned {
                    let mut truncated = Options::new(&argv[..1 + available], driver);
                    assert_eq!(truncated.next().unwrap().1.len(), available);
                    assert!(truncated.next().is_none());
                }
                if owned == 0 {
                    continue;
                }
                for i in 1..=owned {
                    for candidate in ["--", "--rsp-quoting=windows", "-Linside", "--fatal-warnings"] {
                        argv[i] = candidate;
                        let prefix = if driver == Driver::Mingw { &["-m", "i386pep"][..] } else { &[] };
                        let words: Vec<_> = prefix.iter().chain(&argv).copied().collect();
                        let quoting =
                            response_options(words.iter().copied(), Some(OsStr::new(program)), Default::default());
                        assert_ne!(quoting.windows_quoting, Some(true), "{driver:?} {words:?}");
                        assert!(!lld_library_paths(&argv, driver).any(|path| path == "inside"), "{driver:?} {argv:?}");
                        assert_ne!(warning_controls(&argv, driver, true).0, Some(true), "{driver:?} {argv:?}");
                        argv[i] = poison;
                    }
                }
            }
        }
    }
}

#[test]
fn inferred_grammar_shields_quoting_switches() {
    for (program, words) in [
        ("x86_64-w64-mingw32-ld", &["-heap", "--rsp-quoting=windows"][..]),
        ("ld", &["-arch", "arm64", "-sectcreate", "SEG", "sect", "--rsp-quoting=windows"]),
    ] {
        let found = response_options(words.iter().copied(), Some(OsStr::new(program)), Default::default());
        assert_eq!(found.windows_quoting, None, "{program} {words:?}");
    }
}

#[test]
fn pe_frontend_under_a_gnu_name_uses_pe_operand_ownership() {
    let context = bald_driver_options::scan::ResponseContext { pe_frontend: true, ..Default::default() };
    let result = response_options(["-heap", "--rsp-quoting=windows"].into_iter(), Some(OsStr::new("ld.bfd")), context);
    assert_eq!(result.windows_quoting, None);
}

#[test]
fn wasm_selection_and_response_controls_respect_wasm_only_owners() {
    let program = Some(OsStr::new("bald"));
    let explicit = ["--keep-section", "--rsp-quoting=windows", "i386pep"];
    assert_eq!(
        response_options(explicit.into_iter(), Some(OsStr::new("wasm-ld")), Default::default()).windows_quoting,
        None
    );
    let decoy = ["--keep-section", "-mwasm32"];
    assert!(!bald_driver_options::scan::is_wasm_invocation(&decoy, program));
    let args = ["--keep-section", "-mwasm32", "-m", "wasm32", "--keep-section", "--rsp-quoting=windows"];
    assert!(bald_driver_options::scan::is_wasm_invocation(&args, program));
    assert_eq!(response_options(args.into_iter(), program, Default::default()).windows_quoting, None);
}

#[test]
fn a_grammar_cannot_be_selected_by_one_of_its_own_operands() {
    let program = Some(OsStr::new("ld"));
    let args = ["-output-def", "-mi386pep"];
    assert!(!bald_driver_options::scan::select_pe(ProgramDriver::for_program(program), &args, false));
    let args = ["-output-def", "-mi386pep", "-m", "i386pep"];
    assert!(bald_driver_options::scan::select_pe(ProgramDriver::for_program(program), &args, false));
}

#[test]
fn only_visible_selectors_choose_emulation_in_driver_order() {
    for bits in 0u8..64 {
        let set = |bit| bits & (1u8 << bit) != 0u8;
        let (lld, hidden, stop, first_pe, last_pe, default) = (set(0), set(1), set(2), set(3), set(4), set(5));
        let word = |pe| if pe { "i386pe" } else { "elf" };
        let args =
            [if hidden { "-o" } else { "a" }, "-m", word(first_pe), if stop { "--" } else { "b" }, "-m", word(last_pe)];
        let expected = match (!hidden, !stop) {
            (false, false) => default,
            (true, false) => first_pe,
            (false, true) => last_pe,
            (true, true) if lld => first_pe,
            (true, true) => last_pe,
        };
        let program = lld.then(|| OsStr::new("ld.lld"));
        assert_eq!(
            bald_driver_options::scan::select_pe(ProgramDriver::for_program(program), &args, default),
            expected,
            "{args:?}"
        );
    }
}

/// A deliberate divergence, not GNU's or LLD's behavior: both scan raw argv
/// for `-m` before parsing, so `ld.lld --soname -m i386pep` selects LLD's
/// MinGW driver and `x86_64-w64-mingw32-ld --heap -melf_x86_64` the ELF
/// emulation (GNU ld 2.44, LLD 18). Bald selects only from words that are
/// not another option's operand.
#[test]
fn target_selectors_in_declared_operand_slots_do_not_choose_their_own_grammar() {
    use bald_driver_options::scan::{is_wasm_invocation, macho_options, select_pe};
    for row in include_str!("../src/elf.txt").lines().filter(|row| !row.starts_with('#')) {
        let (kind, flag) = row.split_once(' ').unwrap();
        if matches!(kind, "1" | "3") {
            assert!(!select_pe(ProgramDriver::Elf, &[flag, "-m", "i386pep"], false), "{flag}");
        }
    }
    for row in include_str!("../src/gnu-pe.txt").lines().filter(|row| row.starts_with("1 ")) {
        let name = row.split_once(' ').unwrap().1;
        for dash in ["-", "--"] {
            let flag = format!("{dash}{name}");
            assert!(select_pe(ProgramDriver::Ld, &[&flag, "-melf_x86_64"], true), "{flag}");
        }
    }
    for row in include_str!("../src/macho.txt").lines().filter(|row| !row.starts_with('#')) {
        let (kind, flag) = row.split_once(' ').unwrap();
        if bald_args_spelling::program::macho_option(flag) {
            continue;
        }
        let count = match (kind, flag) {
            ("1" | "3", _) | (_, "-source_version") => 1,
            ("6", _) => 2,
            ("7", _) => 3,
            ("8", _) => 4,
            _ => 0,
        };
        for slot in 1..=count {
            let mut words = vec!["value"; count + 1];
            words[0] = flag;
            words[slot] = "-arch";
            assert!(!macho_options(&words), "{words:?}");
        }
    }
    for row in
        include_str!("../../bald-wasm-args/tests/data/input-roles.txt").lines().filter(|row| !row.starts_with('#'))
    {
        let (rule, flag) = row.split_once(' ').unwrap();
        match rule {
            "single" => {}
            "value" => {
                assert!(!is_wasm_invocation(&[flag, "-mwasm32"], None), "{flag}");
            }
            _ => panic!("unclassified Wasm role {row}"),
        }
    }
}

#[test]
fn a_terminator_stops_even_the_largest_logical_response_scan() {
    let words = (0..usize::MAX).map(|i| match i {
        0 => "--",
        i if i == usize::MAX - 1 => "--rsp-quoting=windows",
        _ => "file",
    });
    assert_eq!(response_options(words, Some(OsStr::new("ld64.lld")), Default::default()).windows_quoting, None);
}

#[test]
fn early_scans_use_the_same_gnu_emulation_prefix_as_the_parser() {
    use bald_driver_options::scan::select_pe;
    for name in ["ld", "ld.bfd"] {
        let program = Some(OsStr::new(name));
        let origin = ProgramDriver::for_program(program);
        for selector in [&["-m", "gldi386pep"][..], &["-mgldi386pep"][..]] {
            let args = [selector, &["-heap", "--rsp-quoting=windows"]].concat();
            assert!(select_pe(origin, &args, false), "{name} {selector:?}");
            assert!(select_pe(origin, &args, true), "{name} {selector:?}");
            // In PE mode the heap option owns the apparent startup control.
            assert_eq!(response_options(args.into_iter(), program, Default::default()).windows_quoting, None);
        }
        assert!(!select_pe(origin, &["-m", "gldgldi386pep"], false));
        assert!(!select_pe(origin, &["-o", "-mgldi386pep"], false));
    }
    for origin in [ProgramDriver::Native, ProgramDriver::Elf] {
        assert!(!select_pe(origin, &["-m", "gldi386pep"], false));
    }
}

#[test]
fn quoting_uses_the_last_valid_visible_request_in_the_selected_grammar() {
    let posix = "--rsp-quoting=posix";
    let windows = "--rsp-quoting=windows";
    let separate = "--rsp-quoting";
    let short = "-rsp-quoting=windows";
    for program in ["ld.bfd", "ld.lld", "bald", "wasm-ld", "ld64.lld", "lld-link"] {
        let coff = program == "lld-link";
        let check = |args: &[&str], expected| {
            let found = response_options(args.iter().copied(), Some(OsStr::new(program)), Default::default());
            assert_eq!(found.windows_quoting, expected, "{program} {args:?}");
        };
        check(&[windows, posix], Some(false));
        check(&[posix, windows], Some(true));
        check(&[posix, short], Some(!coff));
        check(&[posix, separate, "windows"], Some(!coff));
        check(&["-rsp-quoting", "windows"], (!coff).then_some(true));
        check(&[posix, separate], Some(false));
        check(&[posix, separate, "other"], Some(false));
        check(&[posix, separate, windows], Some(false));
        check(&[posix, "--", windows], Some(false));
        check(&["--", separate, "windows"], None);
        check(&["--rsp-quoting=WINDOWS", "--rsp-quoting="], None);
    }
}
