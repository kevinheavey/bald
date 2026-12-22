//! gold and mold spellings that Bald under `ld.gold` and `ld.mold` reads
//! differently from gold 1.16 and mold 2.30, found in a fourth audit. The
//! automatic ELF driver promises to accept "GNU, gold, mold and LLVM
//! options" (clanker-docs/compatibility.md). These are regression tests for
//! open bugs: each fails until its bug is fixed.

use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_args_types::Args;
use std::ffi::OsStr;
use std::ops::ControlFlow;
use std::path::Path;

fn parsed<'a>(program: &str, argv: &[&'a str]) -> Args<'a> {
    let diagnostics = Diagnostics::default();
    match bald_test_support_par::par(|par| {
        parse_with_diagnostics_and_program(par, &diagnostics, argv.iter().copied(), Some(OsStr::new(program)))
    }) {
        Ok(ControlFlow::Continue(args)) => args,
        Ok(ControlFlow::Break(text)) => panic!("{program} {argv:?}: unexpected print: {text}"),
        Err(error) => panic!("{program} {argv:?}: {error:#}"),
    }
}

/// gold's `-d` and gold's and mold's `-dc`, `-dp`, `--dc`, `--dp` allocate
/// common symbols (compatibility.md: "mold spellings ... `--dc`, `--dp`
/// work"). Bald refused them as "unknown argument", and ignored `-d`.
#[test]
fn gold_and_mold_define_common_spellings() {
    for program in ["ld.gold", "ld.mold"] {
        for spelling in ["-dc", "-dp", "--dc", "--dp"] {
            assert!(parsed(program, &["a.o", spelling]).elf.linking.force_common, "{program} {spelling}");
        }
    }
    assert!(parsed("ld.gold", &["-r", "-d", "a.o"]).elf.linking.force_common);
}

/// gold's `-z nodump`/`loadfltr` and mold's `-z nodump`/
/// `execstack-if-needed` take effect, as under `ld.bfd`. Bald warned
/// "unknown -z value" and dropped them; without `execstack-if-needed` an
/// object that needs an executable stack then failed to link.
#[test]
fn gold_and_mold_z_keywords() {
    for (program, keyword) in [("ld.gold", "nodump"), ("ld.gold", "loadfltr"), ("ld.mold", "nodump")] {
        let expected = parsed("ld.bfd", &["-shared", "a.o", "-z", keyword]).elf.linking.z_flags.dt_flags_1;
        assert_ne!(expected, 0, "{keyword}");
        let actual = parsed(program, &["-shared", "a.o", "-z", keyword]).elf.linking.z_flags.dt_flags_1;
        assert_eq!(actual, expected, "{program} -z {keyword}");
    }
    let z = |program, keyword| parsed(program, &["-shared", "a.o", "-z", keyword]).elf.linking.z_flags;
    for program in ["ld.gold", "ld.mold"] {
        assert_eq!(z(program, "textoff").notext, Some(true), "{program}");
    }
    assert_eq!(z("ld.gold", "unique").gnu_flags_1 & 1, 1);
    assert!(z("ld.mold", "ibt").cet.ibt);
    assert!(z("ld.mold", "rewrite-endbr").cet.rewrite_endbr);
    // mold's own name is mold, as `clang --ld-path=mold` runs it.
    for program in ["ld.mold", "mold"] {
        let args = parsed(program, &["a.o", "-z", "execstack-if-needed"]);
        assert!(args.elf.linking.z_flags.execstack_if_needed, "{program}");
    }
}

/// A joined `-fNAME` is an auxiliary filter in gold and mold, as in GNU ld;
/// Bald refused it as "unknown flag".
#[test]
fn gold_and_mold_joined_auxiliary_filter() {
    for program in ["ld.gold", "ld.mold"] {
        let args = parsed(program, &["-shared", "a.o", "-flibaux.so"]);
        assert_eq!(args.elf.dynamic.auxiliary, ["libaux.so"], "{program}");
    }
}

/// gold's `-Trodata-segment ADDR` places the read-only segment; Bald read it
/// as `-T` naming a linker script "rodata-segment".
#[test]
fn gold_trodata_segment_is_not_a_script() {
    for argv in [
        &["a.o", "--rosegment", "-Trodata-segment", "0x800000"][..],
        &["a.o", "--rosegment", "-Trodata-segment=0x800000"],
    ] {
        parsed("ld.gold", argv);
    }
}

/// gold and mold take one-dash long options: `-output=oo` writes `oo`.
/// Bald read it as `-o utput=oo` and wrote a file named `utput=oo`.
#[test]
fn gold_and_mold_one_dash_output() {
    for program in ["ld.gold", "ld.mold"] {
        assert_eq!(parsed(program, &["a.o", "-output=oo"]).common.output, Path::new("oo"), "{program}");
    }
}

/// gold documents `--icf [none,all,safe]` with a separate value; Bald
/// refused `--icf all` as "unknown argument: --icf" (`--icf=all` worked).
#[test]
fn gold_icf_takes_a_separate_value() {
    let separate = parsed("ld.gold", &["a.o", "--icf", "all"]);
    let joined = parsed("ld.gold", &["a.o", "--icf=all"]);
    assert_eq!(format!("{:?}", separate.common.icf), format!("{:?}", joined.common.icf));
}

/// lld, mold and gold refuse an unknown `--icf` mode, even before a valid
/// one. The native driver took the joined form as ld64.lld does, and its
/// Mach-O warning never appeared in an ELF link.
#[test]
fn elf_drivers_refuse_unknown_icf_modes() {
    for program in ["bald", "ld.mold", "ld.gold", "ld.lld"] {
        for mode in ["bogus", "ALL", ""] {
            let joined = format!("--icf={mode}");
            for argv in [&["a.o", &joined][..], &["a.o", &joined, "--icf=none"], &["a.o", "--icf", mode]] {
                assert!(crate::support::driver(program, argv.iter().copied()).is_err(), "{program} {argv:?}");
            }
        }
        for mode in ["--icf=all", "--icf=safe", "--icf=none"] {
            assert!(crate::support::driver(program, ["a.o", mode]).is_ok(), "{program} {mode}");
        }
    }
}

/// mold and a prefixed gold select the native driver, which takes Mach-O
/// options, but both linkers refuse them, `-arch` included.
#[test]
fn mold_and_gold_refuse_macho_options() {
    for option in ["--icf=safe_thunks", "-preload", "-dead_strip_dylibs", "--deduplicate-strings"] {
        for program in ["ld.mold", "mold", "ld.gold", "x86_64-linux-gnu-ld.gold"] {
            assert!(crate::support::driver(program, ["a.o", option]).is_err(), "{program} {option}");
        }
        assert!(crate::support::driver("bald", ["a.o", option]).is_ok(), "{option}");
    }
    let macho = ["-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "a.o"];
    assert!(crate::support::driver("ld.mold", macho).is_err());
    assert!(crate::support::driver("ld.mold", ["a.o", "-all_load"]).is_err());
    assert!(crate::support::driver("bald", macho).is_ok());
}

/// mold takes `--spare-program-headers N` with a separate value; Bald
/// handled only `--spare-program-headers=N`.
#[test]
fn mold_spare_program_headers_takes_a_separate_value() {
    assert_eq!(parsed("ld.mold", &["a.o", "--spare-program-headers", "3"]).elf.layout.spare_program_headers, Some(3));
}

/// GNU ld's bare-metal `armelf`/`armelfb`, like `aarch64elf`, define
/// `_stack` and place `.stack` at 0x80000 and write no `PT_GNU_RELRO`; for
/// all of them GNU ignores `-z relro` ("-z relro ignored"). Bald applied
/// the defaults to `aarch64elf` only, and there honoured `-z relro`.
#[test]
fn gnu_bare_metal_arm_defaults() {
    for emulation in ["armelf", "armelfb", "aarch64elf"] {
        for extra in [&[][..], &["-z", "relro"]] {
            let mut argv = vec!["-m", emulation, "a.o"];
            argv.extend_from_slice(extra);
            let args = parsed("ld.bfd", &argv);
            assert!(!args.elf.layout.relro, "{argv:?}");
            assert!(args.elf.layout.section_start.contains(&(".stack".into(), 0x80000)), "{argv:?}");
            assert!(args.elf.dynamic.defsyms.contains(&("_stack".into(), 0x80000)), "{argv:?}");
        }
    }
}

/// gold takes `--no-define-common`; Bald refused it as "unknown argument".
#[test]
fn gold_no_define_common() {
    assert!(parsed("ld.gold", &["-shared", "a.o", "--no-define-common"]).elf.linking.no_define_common);
}
