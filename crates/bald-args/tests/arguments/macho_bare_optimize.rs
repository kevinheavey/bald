use bald_args_common::InputKind;
use std::ops::ControlFlow;

const LINK: [&str; 3] = ["-arch", "arm64", "a.o"];

/// The level, and the files that the command names.
fn read<'a>(program: &str, flags: &[&'a str]) -> Result<(u8, Vec<String>), String> {
    let words: Vec<&'a str> = LINK.into_iter().chain(flags.iter().copied()).collect();
    let ControlFlow::Continue(args) = crate::support::driver(program, words).map_err(|error| error.to_string())? else {
        panic!("unexpected print request");
    };
    let files = args
        .common
        .inputs
        .iter()
        .filter_map(|input| if let InputKind::File(path) = &input.kind { Some(path.to_string()) } else { None });
    Ok((args.macho.optimize, files.collect()))
}

/// ld64.lld's `-O <value>` owns the next word.
#[test]
fn ld64_lld_reads_the_value_of_a_bare_optimize_option() {
    for (value, level) in [("0", 0), ("2", 2), ("33", 3)] {
        assert_eq!(read("ld64.lld", &["-O", value, "b.o"]), Ok((level, vec!["a.o".into(), "b.o".into()])), "{value}");
    }
    assert_eq!(read("ld64.lld", &["-O", "b.o"]), Err("-O: expected a number, got \"b.o\"".into()));
    assert!(read("ld64.lld", &["-O"]).is_err());
}

/// Apple's ld (`Options.cpp` of ld64-956.6) accepts any word that starts with `-O` and never reads
/// a value. clang 21 passes a bare `-O` on.
#[test]
fn an_ld_with_macho_options_reads_no_value() {
    for program in ["ld", "bald"] {
        assert_eq!(read(program, &["-O", "b.o"]), Ok((1, vec!["a.o".into(), "b.o".into()])), "{program}");
    }
}

#[test]
fn every_driver_takes_the_spellings_that_clang_passes_on() {
    for program in ["ld64.lld", "ld", "bald"] {
        for flag in ["-Os", "-Oz", "-Og", "-Ofast", "-O2"] {
            let (level, files) = read(program, &[flag, "b.o"]).unwrap();
            assert!(level > 0 && files == ["a.o", "b.o"], "{program} {flag}");
        }
        assert_eq!(read(program, &["-Os", "-O0"]).unwrap().0, 0, "{program}");
    }
}
