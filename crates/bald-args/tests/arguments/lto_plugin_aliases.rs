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
    ] {
        let aliased = parsed("ld.lld", &[alias, "input.o"]);
        let direct = parsed("ld.lld", &[lld, "input.o"]);
        assert_eq!(aliased.elf.linking.plugin_opts, direct.elf.linking.plugin_opts, "{alias}");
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
