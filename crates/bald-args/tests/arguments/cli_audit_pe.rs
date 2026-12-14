//! Command-line spellings where Bald once parsed differently from LLD 23's
//! COFF and MinGW drivers, or validated values LLVM never reads.

use bald_args_types::Args;
use std::ops::ControlFlow;
use std::path::Path;

fn parse<'a>(program: &str, argv: &[&'a str]) -> anyhow::Result<ControlFlow<String, Args<'a>>> {
    Ok(crate::support::driver(program, argv.iter().copied())?)
}

fn parsed<'a>(program: &str, argv: &[&'a str]) -> anyhow::Result<Args<'a>> {
    match parse(program, argv)? {
        ControlFlow::Continue(args) => Ok(args),
        ControlFlow::Break(text) => anyhow::bail!("unexpected print: {text}"),
    }
}

fn coff<'a>(extra: &[&'a str]) -> anyhow::Result<Args<'a>> {
    let mut argv = vec!["a.obj", "/out:q.exe", "/entry:f", "/subsystem:console"];
    argv.extend_from_slice(extra);
    parsed("lld-link", &argv)
}

/// LLVM reads only the last occurrence of most valued options, so a bad
/// earlier value is no error, but a bad last one still is.
#[test]
fn only_the_last_occurrence_is_validated() {
    for pair in [
        ["/subsystem:bogus", "/subsystem:console"],
        ["/machine:foo", "/machine:x64"],
        ["/version:x", "/version:1.0"],
        ["/osversion:x", "/osversion:6.0"],
        ["/base:zz", "/base:0x140000000"],
        ["/guard:foo", "/guard:no"],
        ["/filealign:zz", "/filealign:512"],
        ["/timestamp:zz", "/timestamp:5"],
        ["/timestamp:zz", "/Brepro"],
        ["/manifest:foo", "/manifest:no"],
        ["/threads:0", "/threads:2"],
    ] {
        assert!(coff(&pair).is_ok(), "{pair:?}");
        assert!(coff(&[pair[1], pair[0]]).is_err() || pair[1] == "/Brepro", "{pair:?} reversed");
    }
    for pair in [
        ["--image-base=zz", "--image-base=0x200000"],
        ["--hash-style=zz", "--hash-style=gnu"],
        ["--threads=0", "--threads=2"],
        ["--color-diagnostics=zz", "--color-diagnostics=never"],
        ["-O9", "-O1"],
    ] {
        assert!(parsed("ld.lld", &["a.o", pair[0], pair[1]]).is_ok(), "{pair:?}");
    }
    assert!(parsed("ld.lld", &["a.o", "--image-base=zz"]).is_err());
    let mingw = ["-m", "i386pep", "a.obj", "--subsystem", "bogus", "--subsystem", "console"];
    assert!(parsed("ld.lld", &mingw).is_ok());
    assert!(parsed("ld.lld", &mingw[..5]).is_err());
}

/// `/pdbpagesize` is read only when a PDB is written.
#[test]
fn pdb_page_size_is_checked_only_with_a_pdb() {
    assert!(coff(&["/pdbpagesize:zz"]).is_ok());
    assert!(coff(&["/pdbpagesize:zz", "/debug"]).is_err());
    assert_eq!(coff(&["/pdbpagesize:4096", "/debug"]).unwrap().pe.pdb_page_size, Some(4096));
}

/// `/map:` names no map; `/mapinfo` is checked only with a map.
#[test]
fn map_and_mapinfo_follow_lld_link() {
    assert_eq!(coff(&["/map:"]).unwrap().pe.map, None);
    assert!(coff(&["/mapinfo:foo"]).is_ok());
    assert!(coff(&["/map", "/mapinfo:foo"]).is_err());
    assert!(coff(&["/map", "/mapinfo:exports"]).unwrap().pe.map_exports);
}

/// `/reproduce` wins over `/linkrepro`, whose empty value is the working
/// directory.
#[test]
fn reproduce_takes_precedence_over_linkrepro() {
    let reproduce = |extra: &[&str]| coff(extra).unwrap().common.reproduce;
    assert_eq!(reproduce(&["/linkrepro:rd", "/reproduce:a.tar"]).as_deref(), Some(Path::new("a.tar")));
    assert_eq!(reproduce(&["/reproduce:a.tar", "/linkrepro:rd"]).as_deref(), Some(Path::new("a.tar")));
    assert_eq!(reproduce(&["/linkrepro:"]).as_deref(), Some(Path::new("repro.tar")));
}

/// `/??` is a help spelling, and LLVM's decimal LTO levels allow zeros.
#[test]
fn help_and_lto_level_spellings() {
    assert!(matches!(parse("lld-link", &["/??"]).unwrap(), ControlFlow::Break(_)));
    assert!(coff(&["/opt:lldlto=03", "/opt:lldltocgo=03", "/opt:ltodebugpassmanager"]).is_ok());
    assert!(coff(&["/opt:lldlto=+3"]).is_err());
}

#[test]
fn only_llvm_treats_colons_as_part_of_an_excluded_symbol() {
    let exclude = "--exclude-symbols=a:b,c";
    let args = ["-m", "i386pep", "a.obj", exclude];
    assert_eq!(parsed("ld.lld", &args).unwrap().pe.excluded_symbols, ["a:b", "c"]);
    assert_eq!(parsed("ld.bfd", &args).unwrap().pe.excluded_symbols, ["a", "b", "c"]);
    for words in [["/DLL", exclude, "a.obj"], [exclude, "/DLL", "a.obj"]] {
        assert_eq!(parsed("bald", &words).unwrap().pe.excluded_symbols, ["a", "b", "c"]);
    }
}

/// ld.lld's MinGW driver passes these on as lld-link does: an empty minor
/// version is 0, an empty symbol list excludes nothing, and an empty
/// `--Xlink=` argument is skipped.
#[test]
fn mingw_options_take_empty_values() {
    for arg in ["--minor-subsystem-version=", "--minor-os-version=", "--exclude-symbols=", "--Xlink="] {
        let argv = ["-m", "i386pep", "a.obj", "--entry", "f", arg];
        assert!(parsed("ld.lld", &argv).is_ok(), "{arg}");
    }
    let argv = ["-m", "i386pep", "a.obj", "--major-subsystem-version=7", "--minor-subsystem-version="];
    assert_eq!(parsed("ld.lld", &argv).unwrap().pe.header.subsystem_version, (7, 0));
    assert!(parsed("ld.lld", &["-m", "i386pep", "a.obj", "--major-subsystem-version="]).is_err());
    assert!(parsed("x86_64-w64-mingw32-ld", &["a.obj", "--exclude-symbols="]).is_ok());
}

/// ld64.lld warns about an unknown `--icf` mode, unless a later one
/// replaces it.
#[test]
fn macho_unknown_icf_modes_warn_and_fold_nothing() {
    let base = ["-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "m.o", "-dylib"];
    let warnings = |extra: &[&str]| {
        let argv: Vec<&str> = base.iter().chain(extra).copied().collect();
        parsed("ld64.lld", &argv).unwrap().macho.warnings
    };
    let unknown = |warnings: &[String]| warnings.iter().filter(|w| w.starts_with("unknown --icf=OPTION")).count();
    assert_eq!(unknown(&warnings(&["--icf=foo"])), 1);
    assert_eq!(unknown(&warnings(&["--icf=foo", "--icf=all"])), 0);
    assert_eq!(unknown(&warnings(&["--icf=foo", "--icf=none"])), 0);
    assert_eq!(unknown(&warnings(&["--icf=foo", "--icf=bar"])), 1);
}

/// lld-link reads only `--rsp-quoting=`, validating its last occurrence.
#[test]
fn coff_response_quoting_last_wins() {
    assert!(coff(&["--rsp-quoting=bogus", "--rsp-quoting=windows"]).is_ok());
    assert!(coff(&["--rsp-quoting=bogus"]).is_err());
}

/// lld-link's `/threads` and ld64.lld's `--read-workers` read their counts
/// into a 32-bit unsigned: LLD 23 refuses 4294967296.
#[test]
fn thread_counts_fit_32_bits() {
    let macho = ["-arch", "arm64", "-platform_version", "macos", "11.0", "12.0", "a.o"];
    for (count, ok) in [("4294967295", true), ("4294967296", false), ("0xffffffffffffffff", false)] {
        let flag = format!("--read-workers={count}");
        let argv: Vec<&str> = macho.iter().copied().chain([flag.as_str()]).collect();
        assert_eq!(parsed("ld64.lld", &argv).is_ok(), ok, "{count}");
        let flag = format!("/threads:{count}");
        assert_eq!(parsed("lld-link", &[&flag, "a.obj"]).is_ok(), ok, "{count}");
    }
}

/// ld.lld's MinGW driver reads `--error-limit` into an int and refuses
/// 2147483648 (LLD 23); the ELF driver takes any 64-bit count.
#[test]
fn mingw_error_limits_fit_an_int() {
    for (value, ok) in [("2147483647", true), ("2147483648", false), ("4294967296", false)] {
        let flag = format!("--error-limit={value}");
        assert_eq!(parsed("ld.lld", &["-m", "i386pep", &flag, "a.o"]).is_ok(), ok, "{value}");
        assert_eq!(parsed("ld.lld", &[&flag, "-m", "i386pep", "a.o"]).is_ok(), ok, "{value}");
        assert!(parsed("ld.lld", &[&flag, "a.o"]).is_ok(), "{value}");
    }
}
