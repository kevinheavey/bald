//! Plugin-option spellings clang passes that ld.lld reads as its own LTO
//! options, in ELF and MinGW links.

use std::ops::ControlFlow;

fn parsed<'a>(program: &str, argv: &[&'a str]) -> bald_args_types::Args<'a> {
    let ControlFlow::Continue(args) = crate::support::driver(program, argv.iter().copied()).unwrap() else {
        panic!("unexpected informational option")
    };
    args
}

#[test]
fn elf_plugin_aliases_read_as_the_lld_options() {
    for (alias, lld) in [
        ("-plugin-opt=thinlto-prefix-replace=old/;new/;native/", "--thinlto-prefix-replace=old/;new/;native/"),
        ("-plugin-opt=save-temps", "--save-temps"),
        ("--plugin-opt=O02", "--lto-O02"),
        ("-plugin-opt=lto-partitions=-1", "--lto-partitions=-1"),
    ] {
        // LLD takes a native prefix only with an index list.
        let options = |option| parsed("ld.lld", &[option, "--thinlto-index-only=list", "input.o"]);
        let (aliased, direct) = (options(alias), options(lld));
        assert_eq!(aliased.elf.linking.plugin_opts, direct.elf.linking.plugin_opts, "{alias}");
    }
}

#[test]
fn elf_plugin_alias_values_are_checked_as_the_lld_options() {
    for alias in ["--plugin-opt=O9", "--plugin-opt=O", "--plugin-opt=lto-partitions=0", "-plugin-opt=lto-partitions=x"]
    {
        assert!(crate::support::driver("ld.lld", [alias, "input.o"]).is_err(), "{alias}");
    }
}

#[test]
fn mingw_takes_clangs_profile_and_split_dwarf_plugin_options() {
    let mingw = |option| parsed("ld.lld", &["-m", "i386pep", option, "input.o"]).pe.lto_tuning;
    assert_eq!(mingw("-plugin-opt=dwo_dir=dwo").dwo_dir, Some("dwo".into()));
    let profile = mingw("-plugin-opt=cs-profile-path=x.profdata").profiles.unwrap();
    assert_eq!(profile.cs_profile, Some("x.profdata".into()));
    assert!(mingw("-plugin-opt=cs-profile-generate").profiles.unwrap().generate_cs);
}

#[test]
fn mingw_reads_the_plugin_optimization_level_as_lld_link_does() {
    let level = |option| parsed("ld.lld", &["-m", "i386pep", option, "input.o"]).pe.lto_tuning.backend;
    assert_eq!(level("--plugin-opt=O02").last().map(String::as_str), Some("-O2"));
    for option in ["--plugin-opt=O9", "--plugin-opt=O"] {
        assert!(crate::support::driver("ld.lld", ["-m", "i386pep", option, "input.o"]).is_err(), "{option}");
    }
}

#[test]
fn object_suffix_replacements_need_old_and_new_as_lld_reads_them() {
    for program in ["ld.lld", "ld64.lld"] {
        let target: &[&str] = if program == "ld64.lld" { &["-arch", "arm64"] } else { &[] };
        let link = |option| crate::support::driver(program, target.iter().copied().chain([option, "input.o"]));
        for option in ["--thinlto-object-suffix-replace=a", "--thinlto-object-suffix-replace=a;"] {
            assert!(link(option).is_err(), "{program} {option}");
        }
        assert!(link("--thinlto-object-suffix-replace=;b").is_ok(), "{program}");
    }
}

#[test]
fn elf_checks_codegen_against_the_effective_gold_optimization_level() {
    for argv in [
        &["--lto-CGO2", "input.o"][..],
        &["--lto-CGO3", "-plugin-opt=O3", "input.o"],
        &["--lto-O0", "--lto-CGO0", "input.o"],
        &["--lto-CGO4", "--lto-CGO1", "--lto-O2", "--plugin-opt=O1", "input.o"],
    ] {
        let args = parsed("ld.lld", argv);
        assert!(args.elf.linking.plugin_opts.iter().all(|arg| arg.starts_with('O')));
    }
    for option in ["--lto-CGO1", "--lto-CGO4", "--lto-CGO", "--lto-CGO=2"] {
        assert!(crate::support::driver("ld.lld", ["-plugin-opt=O2", option, "input.o"]).is_err(), "{option}");
    }
}
