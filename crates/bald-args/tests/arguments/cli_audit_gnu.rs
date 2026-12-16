//! Command-line spellings where Bald once parsed differently from GNU ld 2.44
//! or LLD 23.

use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_args_types::Args;
use std::ffi::OsStr;
use std::ops::ControlFlow;

fn parse<'a>(diagnostics: &Diagnostics, program: &str, argv: &[&'a str]) -> anyhow::Result<Args<'a>> {
    match bald_test_support_par::par(|par| {
        parse_with_diagnostics_and_program(par, diagnostics, argv.iter().copied(), Some(OsStr::new(program)))
    })? {
        ControlFlow::Continue(args) => Ok(args),
        ControlFlow::Break(text) => anyhow::bail!("unexpected print: {text}"),
    }
}

fn parsed<'a>(program: &str, argv: &[&'a str]) -> anyhow::Result<Args<'a>> {
    parse(&Diagnostics::default(), program, argv)
}

/// GNU ld opens `-o -` as a file named `-`; LLVM's drivers stream to stdout.
#[test]
fn only_llvm_drivers_stream_a_dash_output() {
    for program in ["ld.bfd", "x86_64-w64-mingw32-ld"] {
        let args = parsed(program, &["a.o", "-o", "-"]).unwrap();
        assert_eq!(args.common.output, std::path::Path::new("./-"), "{program}");
    }
    for (program, argv) in [("ld.lld", ["a.o", "-o", "-"]), ("lld-link", ["a.obj", "/out:-", "/entry:f"])] {
        let args = parsed(program, &argv).unwrap();
        assert_eq!(args.common.output, std::path::Path::new("-"), "{program}");
    }
}

/// `--print-output-format` with inputs prints the format and links them.
#[test]
fn gnu_print_output_format_still_links_its_inputs() {
    let args = parsed("ld.bfd", &["--print-output-format", "a.o", "-o", "out"]).unwrap();
    assert_eq!(args.common.output, std::path::Path::new("out"));
}

/// The style is everything after the first `=`.
#[test]
fn equals_signs_split_values_where_the_reference_splits_them() {
    for program in ["ld.bfd", "ld.lld"] {
        assert!(parsed(program, &["--hash-style=gnu=sysv", "a.o"]).is_err(), "{program}");
    }
    for rule in ["dead-reloc-in-nonalloc=a=b=5", "dead-reloc-in-nonalloc==5", "dead-reloc-in-nonalloc=.debug="] {
        assert!(parsed("ld.lld", &["-z", rule, "a.o"]).is_err(), "{rule}");
    }
    let args = parsed("ld.lld", &["-z", "dead-reloc-in-nonalloc=.debug_*=0x1", "a.o"]).unwrap();
    assert_eq!(args.elf.linking.z_flags.dead_reloc, [(".debug_*".to_owned(), 1)]);
    // LLD reads the level with getAsInteger(0): no sign, not empty, radix prefixes.
    for rule in ["a=b=zlib", ".debug*=zlib:+3", ".debug*=", ".debug*=zlib:", ".debug*=zlib:00009"] {
        assert!(parsed("ld.lld", &[&format!("--compress-sections={rule}"), "a.o"]).is_err(), "{rule}");
    }
    assert!(parsed("ld.lld", &["--compress-sections=.debug*=zlib", "a.o"]).is_ok());
    assert!(parsed("ld.lld", &["--compress-sections=.debug*=zlib:0x3", "a.o"]).is_ok());
}

/// A `-` ends a `--defsym` name in both GNU's and LLD's expression lexers.
#[test]
fn defsym_names_stop_at_a_minus_sign() {
    for program in ["ld.bfd", "ld.lld"] {
        assert!(parsed(program, &["--defsym", "x-y=5", "a.o"]).is_err(), "{program}");
        let args = parsed(program, &["--defsym", "x_y.z=5", "a.o"]).unwrap();
        assert_eq!(args.elf.dynamic.defsyms, [("x_y.z".to_owned(), 5)], "{program}");
    }
}

/// `--lto-O` is joined only: a following word is an input.
#[test]
fn lto_optimization_levels_are_joined_only() {
    assert!(parsed("ld.lld", &["--lto-O", "3", "a.o"]).is_err());
    assert!(parsed("ld.lld", &["--lto-O3", "a.o"]).is_ok());
    assert!(parsed("ld.bfd", &["--lto-O=3", "a.o"]).is_ok());
}

/// LLD 23 and GNU ld only warn about `-z norelro-nonalloc`, which neither knows.
#[test]
fn unknown_z_keywords_only_warn() {
    let diagnostics = Diagnostics::default();
    parse(&diagnostics, "ld.lld", &["-z", "norelro-nonalloc", "a.o"]).unwrap();
    assert_eq!(diagnostics.warnings(), 1);
}

/// GNU lexsup refuses -r and -i before the end of a short cluster, and
/// clusters -w (--no-warnings) like any other flag.
#[test]
fn gnu_short_clusters_follow_lexsup() {
    for cluster in ["-rs", "-is", "-ri", "-ix"] {
        assert!(parsed("ld.bfd", &["a.o", cluster]).is_err(), "{cluster}");
    }
    for cluster in ["-sr", "-sw", "-ws", "-sv"] {
        assert!(parsed("ld.bfd", &["a.o", cluster]).is_ok(), "{cluster}");
    }
}

/// aarch64's `--pic-veneer` makes `--pic` ambiguous only for Arm emulations.
#[test]
fn arm_only_options_join_only_arm_abbreviations() {
    let args = parsed("ld.bfd", &["-m", "elf_x86_64", "--pic", "a.o"]).unwrap();
    assert_eq!(args.elf.output_kind, bald_args_elf::OutputKind::Pie);
    assert!(parsed("ld.bfd", &["-m", "aarch64linux", "--pic", "a.o"]).is_err());
    assert!(parsed("ld.bfd", &["-m", "elf_x86_64", "--stub", "4", "a.o"]).is_err());
}

/// GNU ld closes each group left open with a warning, which
/// `--fatal-warnings` counts.
#[test]
fn unclosed_gnu_groups_warn_once_each() {
    let diagnostics = Diagnostics::default();
    parse(&diagnostics, "ld.bfd", &["--start-group", "-(", "a.o"]).unwrap();
    assert_eq!(diagnostics.warnings(), 2);
    let diagnostics = Diagnostics::default();
    parse(&diagnostics, "ld.bfd", &["--start-group", "a.o", "--end-group"]).unwrap();
    assert_eq!(diagnostics.warnings(), 0);
}

/// GNU ld drops a leading `gld` from an emulation name, PE ones included;
/// ld.lld does not.
#[test]
fn gnu_emulations_may_carry_a_gld_prefix() {
    for program in ["x86_64-w64-mingw32-ld", "ld.bfd"] {
        assert!(parsed(program, &["-m", "gldi386pep", "a.obj", "-e", "f"]).is_ok(), "{program}");
    }
    assert!(parsed("ld.lld", &["-m", "gldi386pep", "a.obj"]).is_err());
}

/// GNU ld has no `--rsp-quoting`; LLD validates only its last occurrence.
#[test]
fn response_quoting_is_llvms_and_last_wins() {
    for program in ["ld.bfd", "x86_64-w64-mingw32-ld"] {
        assert!(parsed(program, &["--rsp-quoting=posix", "a.o"]).is_err(), "{program}");
    }
    assert!(parsed("ld.lld", &["--rsp-quoting=bogus", "--rsp-quoting=posix", "a.o"]).is_ok());
    assert!(parsed("ld.lld", &["--rsp-quoting", "bogus", "--rsp-quoting", "posix", "a.o"]).is_ok());
    assert!(parsed("ld.lld", &["--rsp-quoting=bogus", "a.o"]).is_err());
}

/// Windows file names ignore case, so `LD.BFD.EXE` is GNU ld.
#[test]
fn upper_case_gnu_program_names_select_gnu_ld() {
    let args = parsed("LD.BFD.EXE", &["a.o", "-o", "-"]).unwrap();
    assert_eq!(args.common.output, std::path::Path::new("./-"));
}

/// LLVM's getAsInteger takes no `+`; hotness thresholds are `auto` or an
/// integer, read from the last occurrence.
#[test]
fn llvm_integers_take_no_plus_sign() {
    assert!(parsed("ld.lld", &["--split-stack-adjust-size", "+5", "a.o"]).is_err());
    assert!(parsed("ld.lld", &["--split-stack-adjust-size", "5", "a.o"]).is_ok());
    for value in ["+2", "", "0x5"] {
        let arg = format!("--opt-remarks-hotness-threshold={value}");
        assert!(parsed("ld.lld", &[&arg, "a.o"]).is_err(), "{value}");
    }
    for value in ["auto", "-5", "7"] {
        let arg = format!("--opt-remarks-hotness-threshold={value}");
        assert!(parsed("ld.lld", &[&arg, "a.o"]).is_ok(), "{value}");
    }
    let argv = ["--opt-remarks-hotness-threshold=zz", "--opt-remarks-hotness-threshold=5", "a.o"];
    assert!(parsed("ld.lld", &argv).is_ok());
}

/// GNU declares `--map-whole-files` with an optional, ignored argument.
#[test]
fn map_whole_files_takes_an_ignored_value() {
    for arg in ["--map-whole-files=1", "--no-map-whole-files=x"] {
        assert!(parsed("ld.bfd", &[arg, "a.o"]).is_ok(), "{arg}");
    }
}
