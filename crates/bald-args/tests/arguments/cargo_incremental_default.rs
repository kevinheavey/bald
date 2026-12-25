//! Cargo target classification controls the default incremental layout.

use bald_args_diagnostics::Diagnostics;
use bald_args_incremental::{CargoTarget, Hints};
use std::ffi::OsStr;
use std::ops::ControlFlow;

fn incremental(program: &str, flags: &[&str], cargo_target: CargoTarget) -> bool {
    let hints = Hints { cargo_target, ..Hints::default() };
    let (ControlFlow::Continue(args), _) = bald_test_support_par::par(|par| {
        bald_args::parse_link(
            par,
            &Diagnostics::default(),
            flags.iter().copied(),
            Some(OsStr::new(program)),
            hints,
            &mut None.into(),
            false,
        )
    })
    .unwrap() else {
        panic!("expected link arguments")
    };
    args.elf.linking.incremental
}

const EXECUTABLE: &[&str] = &["-arch", "arm64", "-platform_version", "macos", "11.0.0", "11.0.0", "main.o"];
const DYLIB: &[&str] = &["-dylib", "-arch", "arm64", "-platform_version", "macos", "11.0.0", "11.0.0", "main.o"];

#[test]
fn cargo_tests_and_build_scripts_link_mach_o_executables_without_the_layout() {
    assert!(incremental("ld64.lld", EXECUTABLE, CargoTarget::Other));
    assert!(!incremental("ld64.lld", EXECUTABLE, CargoTarget::TestOrScript));
    let explicit = [&["--incremental"], EXECUTABLE].concat();
    assert!(incremental("ld64.lld", &explicit, CargoTarget::TestOrScript));
}

#[test]
fn the_cargo_default_leaves_libraries_and_other_formats_alone() {
    assert!(incremental("ld64.lld", DYLIB, CargoTarget::TestOrScript));
    assert!(incremental("ld.lld", &["main.o"], CargoTarget::TestOrScript));
}

#[test]
fn cargo_sets_the_binary_name_only_for_binaries_and_examples() {
    let name = Some(OsStr::new("parse"));
    assert_eq!(CargoTarget::classify(name, false), CargoTarget::TestOrScript);
    assert_eq!(CargoTarget::classify(name, true), CargoTarget::Binary);
    for bin in [false, true] {
        assert_eq!(CargoTarget::classify(Some(OsStr::new("build_script_main")), bin), CargoTarget::TestOrScript);
    }
    assert_eq!(CargoTarget::classify(None, false), CargoTarget::Other);
    assert_eq!(CargoTarget::classify(None, true), CargoTarget::Binary);
}

/// rustc's debug links pass `/DEBUG /OPT:REF,NOICF`: by the flags alone, no
/// Cargo variable needed, they take the layout and still drop unused code.
#[test]
fn pe_debug_links_that_refuse_folding_keep_the_layout_beside_ref() {
    for program in ["lld-link", "link"] {
        for target in [CargoTarget::Binary, CargoTarget::TestOrScript, CargoTarget::Other] {
            let on = |flags: &[&str]| incremental(program, &[flags, &["main.obj"]].concat(), target);
            assert!(on(&["/debug", "/opt:ref,noicf"]));
            assert!(on(&["/opt:noicf", "/debug", "/opt:ref"]));
            assert!(on(&["/debug", "/opt:ref,noicf", "/incremental"]));
            assert!(on(&["/debug"]));
            assert!(!on(&["/opt:ref,noicf"]));
            assert!(!on(&["/debug", "/opt:ref"]));
            assert!(!on(&["/debug", "/opt:ref,icf"]));
            assert!(!on(&["/debug", "/opt:icf"]));
            assert!(!on(&["/debug", "/opt:ref,noicf", "/incremental:no"]));
            assert!(!on(&["/debug", "/opt:ref,noicf", "/profile"]));
        }
    }
}

#[test]
fn objects_in_a_filelist_decide_the_layout_as_operands_do() {
    // The probe reports release objects when it is shown `listed.o`, and
    // nothing readable otherwise (which leaves the layout on).
    let probe: bald_args_incremental::DebugProbe =
        |paths| paths.iter().any(|path| path.ends_with("listed.o")).then_some(false);
    let directory = std::env::temp_dir().join(format!("bald-filelist-probe-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let list = directory.join("inputs");
    std::fs::write(&list, "listed.o\n").unwrap();
    let parse = |flags: &[&str]| {
        let hints = Hints { debug_info: Some(probe), ..Hints::default() };
        let (ControlFlow::Continue(args), _) = bald_test_support_par::par(|par| {
            bald_args::parse_link(
                par,
                &Diagnostics::default(),
                flags.iter().copied(),
                Some(OsStr::new("ld64.lld")),
                hints,
                &mut None.into(),
                false,
            )
        })
        .unwrap() else {
            panic!("expected link arguments")
        };
        args.elf.linking.incremental
    };
    let base = ["-arch", "arm64", "-platform_version", "macos", "11.0.0", "11.0.0"];
    let operand = parse(&[&base[..], &["listed.o"]].concat());
    let listed = parse(&[&base[..], &["-filelist", list.to_str().unwrap()]].concat());
    std::fs::remove_dir_all(directory).unwrap();
    assert!(!operand);
    assert!(!listed);
}

/// A GCC driver's `-O` counts as a release build's, except where the
/// objects have debug information, an output's first link leaves no room and
/// a later one has a cache that uses it.
#[test]
fn an_optimizing_gcc_driver_leaves_the_layout_to_objects_with_debug_information() {
    let hints = |debug: bool, lto: bool| Hints {
        compiler_optimized: true,
        debug_info: Some(if debug { |_| Some(true) } else { |_| Some(false) }),
        gcc_lto: Some(if lto { |_| Some(true) } else { |_| Some(false) }),
        ..Hints::default()
    };
    let parse = |program: &str, flags: &[&str], hints: Hints| {
        let cache = if flags.contains(&"--cache=0") { None } else { Some("--cache=named.cache") };
        let (ControlFlow::Continue(args), _) = bald_test_support_par::par(|par| {
            bald_args::parse_link(
                par,
                &Diagnostics::default(),
                flags.iter().copied().chain(cache),
                Some(OsStr::new(program)),
                hints,
                &mut None.into(),
                false,
            )
        })
        .unwrap() else {
            panic!("expected link arguments")
        };
        args.elf.linking.incremental
    };
    let debug = hints(true, false);
    for program in ["ld.lld", "ld.bfd"] {
        // Hosts other than Unix leave room at the first link.
        assert_eq!(parse(program, &["main.o"], debug), cfg!(unix), "{program}");
        for release in ["-O1", "-s", "-r", "--cache=0", "-Ttext=0x10000"] {
            assert!(!parse(program, &["main.o", release], debug), "{program} {release}");
        }
        assert!(!parse(program, &["main.o"], hints(false, false)), "{program}");
        assert!(!parse(program, &["main.o"], hints(true, true)), "{program}");
        assert!(!parse(program, &["main.o"], Hints { compiler_lto: true, ..debug }), "{program}");
        assert!(!parse(program, &["main.o"], Hints { debug_info: Some(|_| None), ..debug }), "{program}");
        let mingw = |flags: &[&str], hints| parse(program, &[&["-m", "i386pep", "main.o"], flags].concat(), hints);
        assert!(mingw(&[], debug), "{program}");
        // The last two leave room at the first link.
        for release in ["-O1", "-s", "--cache=0", "-S", "--pdb=a.pdb"] {
            assert!(!mingw(&[release], debug), "{program} {release}");
        }
        assert!(!mingw(&[], hints(false, false)), "{program}");
        assert!(!mingw(&[], hints(true, true)), "{program}");
        assert!(!mingw(&[], Hints { compiler_lto: true, ..debug }), "{program}");
    }
    let macho = ["-arch", "arm64", "-platform_version", "macos", "11.0.0", "11.0.0", "main.o"];
    assert!(!parse("ld64.lld", &macho, debug));
}
