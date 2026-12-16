//! Command-line spellings found in a second audit against GNU ld 2.44 and
//! LLD 23, where Bald read the command line differently.

use bald_args::parse_with_diagnostics_and_program;
use bald_args_common::InputKind;
use bald_args_diagnostics::Diagnostics;
use bald_args_types::Args;
use std::ffi::OsStr;
use std::ops::ControlFlow;
use std::path::Path;

fn parsed<'a>(program: &str, argv: &[&'a str]) -> anyhow::Result<Args<'a>> {
    let diagnostics = Diagnostics::default();
    match bald_test_support_par::par(|par| {
        parse_with_diagnostics_and_program(par, &diagnostics, argv.iter().copied(), Some(OsStr::new(program)))
    })? {
        ControlFlow::Continue(args) => Ok(args),
        ControlFlow::Break(text) => anyhow::bail!("unexpected print: {text}"),
    }
}

fn files<'a>(args: &'a Args<'_>) -> Vec<&'a str> {
    (args.common.inputs.iter())
        .filter_map(|input| match &input.kind {
            InputKind::File(path) => Some(path.as_ref()),
            InputKind::Lib(name) => Some(name.as_ref()),
            InputKind::NativeFile(_) | InputKind::ScriptFile(_) | InputKind::Framework(_) => None,
        })
        .collect()
}

fn coff<'a>(extra: &[&'a str]) -> anyhow::Result<Args<'a>> {
    let mut argv = vec!["a.obj", "/out:q.exe", "/entry:f", "/subsystem:console"];
    argv.extend_from_slice(extra);
    parsed("lld-link", &argv)
}

/// After `-w`, GNU takes a valued letter's tail in a cluster as its value;
/// with warnings on it refuses the cluster.
#[test]
fn gnu_clusters_after_w_take_a_joined_value() {
    assert_eq!(parsed("ld.bfd", &["a.o", "-wefoo"]).unwrap().common.entry.text(), "foo");
    assert_eq!(parsed("ld.bfd", &["a.o", "-xwefoo"]).unwrap().common.entry.text(), "foo");
    assert_eq!(parsed("ld.bfd", &["a.o", "-w", "-sefoo"]).unwrap().common.entry.text(), "foo");
    assert!(parsed("ld.bfd", &["a.o", "-sxefoo"]).is_err());
    // Not lld-link's /WX.
    assert!(parsed("ld.bfd", &["a.o", "-wx"]).is_ok());
}

/// GNU keeps `--spare-dynamic-tags` in an `unsigned int`.
#[test]
fn spare_dynamic_tags_wrap_to_32_bits() {
    let args = parsed("ld.bfd", &["a.o", "--spare-dynamic-tags=4294967296"]).unwrap();
    assert_eq!(args.elf.linking.spare_dynamic_tags, Some(0));
    let args = parsed("ld.bfd", &["a.o", "--spare-dynamic-tags=-1"]).unwrap();
    assert_eq!(args.elf.linking.spare_dynamic_tags, Some(u64::from(u32::MAX)));
}

/// `-z` keywords lld acts on that Bald cannot honour are refused, not
/// dropped with an "unknown" warning.
#[test]
fn lld_z_keywords_bald_cannot_honour_are_errors() {
    assert!(parsed("ld.lld", &["a.o", "-z", "ifunc-noplt"]).is_err());
    assert!(parsed("ld.lld", &["a.o", "-z", "hazardplt"]).is_ok());
}

/// LLD's OpenBSD markers are kept for the program-header table; GNU ld
/// ignores both keywords.
#[test]
fn openbsd_z_markers_are_lld_only() {
    let args = parsed("ld.lld", &["a.o", "-z", "wxneeded", "-z", "nobtcfi"]).unwrap();
    let z = &args.elf.linking.z_flags;
    assert!(z.wxneeded && z.nobtcfi);
    let args = parsed("ld.lld", &["a.o", "-z", "nobtcfi"]).unwrap();
    assert!(!args.elf.linking.z_flags.wxneeded && args.elf.linking.z_flags.nobtcfi);
    let args = parsed("ld.bfd", &["a.o", "-z", "wxneeded", "-z", "nobtcfi"]).unwrap();
    assert!(!args.elf.linking.z_flags.wxneeded && !args.elf.linking.z_flags.nobtcfi);
}

/// An explicit /incremental is ignored beside /profile or an explicit REF
/// or ICF, with lld-link's warnings; the default REF does not (link.exe).
#[test]
fn lld_link_ignores_incremental_beside_explicit_conflicts() {
    for (extra, warning) in [
        (&["/incremental"][..], None),
        (&["/incremental", "/opt:ref"], Some("REF is enabled")),
        (&["/incremental", "/debug", "/opt:icf"], Some("ICF is enabled")),
        (&["/incremental", "/profile"], Some("'/profile'")),
        (&["/incremental", "/debug"], None),
    ] {
        let args = coff(extra).unwrap();
        assert_eq!(args.elf.linking.incremental, warning.is_none(), "{extra:?}");
        match (args.pe.incremental_ignored, warning) {
            (Some(actual), Some(expected)) => assert!(actual.contains(expected), "{actual}"),
            (actual, expected) => assert_eq!(actual.is_some(), expected.is_some(), "{extra:?}"),
        }
    }
}

/// The /incremental that /debug implies is off beside /profile or /order,
/// without the warning an explicit one gets, so /wx still links.
#[test]
fn lld_link_implied_incremental_is_quietly_off_beside_profile_or_order() {
    let order = std::env::temp_dir().join(format!("bald-order-{}.txt", std::process::id()));
    std::fs::write(&order, "f\n").unwrap();
    let order = format!("/order:@{}", order.display());
    for extra in [&["/debug", "/profile"][..], &["/debug", &order], &["/debug:symtab", "/profile"]] {
        let args = coff(extra).unwrap();
        assert!(!args.elf.linking.incremental, "{extra:?}");
        assert_eq!(args.pe.incremental_ignored, None, "{extra:?}");
    }
    assert!(coff(&["/debug"]).unwrap().elf.linking.incremental);
}

/// An empty /pdbaltpath: records the PDB path; a bare `-` is an input.
#[test]
fn lld_link_empty_pdbaltpath_and_dash_input() {
    assert_eq!(coff(&["/debug", "/pdbaltpath:"]).unwrap().pe.pdb_alt_path, None);
    assert!(files(&coff(&["-"]).unwrap()).contains(&"-"));
}

/// lld's MinGW driver takes `--subsystem default` as no subsystem, so the
/// image's subsystem is inferred.
#[test]
fn mingw_default_subsystem_is_inferred() {
    let args = parsed("ld.lld", &["-m", "i386pep", "a.o", "--subsystem", "default"]).unwrap();
    assert!(args.pe.subsystem.is_none());
}

/// GNU ld and lld's MinGW driver have no lld-link `-name:value` spellings:
/// `-entry:x` is `-e ntry:x`.
#[test]
fn mingw_one_dash_words_are_gnu_short_options() {
    for program in ["x86_64-w64-mingw32-ld", "ld.lld"] {
        let argv: &[&str] =
            if program == "ld.lld" { &["-m", "i386pep", "a.o", "-entry:main"] } else { &["a.o", "-entry:main"] };
        assert_eq!(parsed(program, argv).unwrap().common.entry.text(), "ntry:main", "{program}");
    }
    // Both take a one-dash `--output-def`, with a separate value.
    for argv in [&["-m", "i386pep", "a.o", "-output-def", "x.def"][..], &["a.o", "-output-def", "x.def"]] {
        let program = if argv.len() == 5 { "ld.lld" } else { "x86_64-w64-mingw32-ld" };
        assert_eq!(parsed(program, argv).unwrap().pe.output_def.as_deref(), Some(Path::new("x.def")), "{program}");
    }
}

/// ld64.lld spells `--lto-O` with two dashes: `-lto-O2` is `-l to-O2`; and
/// it takes `=` at the start of a path as written.
#[test]
fn ld64_library_and_path_spellings() {
    let base = ["-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-dylib", "a.o"];
    let mut argv = base.to_vec();
    argv.push("-lto-O2");
    assert!(files(&parsed("ld64.lld", &argv).unwrap()).contains(&"to-O2"));
    let mut argv = base.to_vec();
    argv.extend(["=m.o", "-L=lib"]);
    let args = parsed("ld64.lld", &argv).unwrap();
    assert!(files(&args).contains(&"=m.o"));
    assert!(args.common.lib_dirs.iter().any(|dir| dir == Path::new("=lib")));
}

/// A PIE laid out by -n or -N parses in every flavor: GNU ld refuses only
/// the layouts that leave PT_PHDR outside every LOAD, which the layout
/// decides (`elf_script_program_headers::unpaged_pies_link_where_gnu_ld_links_them`).
#[test]
fn unpaged_pies_parse() {
    // GNU's -r also does what -N does.
    for (program, argv) in [
        ("ld.bfd", &["-n", "-pie", "a.o"][..]),
        ("ld.bfd", &["-pie", "-N", "a.o"]),
        ("ld.bfd", &["--omagic", "-pie", "a.o"]),
        ("ld.bfd", &["-pie", "-n", "--no-omagic", "a.o"]),
        ("ld.bfd", &["-N", "a.o"]),
        ("ld.bfd", &["-r", "-no-pie", "-pie", "a.o"]),
        ("ld.bfd", &["-r", "-no-pie", "--no-omagic", "-pie", "a.o"]),
        ("ld.lld", &["-r", "-no-pie", "a.o"]),
        ("ld.lld", &["-n", "-pie", "a.o"]),
        ("bald", &["-N", "a.o"]),
        ("bald", &["-n", "-pie", "a.o"]),
    ] {
        assert!(parsed(program, argv).is_ok(), "{program} {argv:?}");
    }
}

/// gold's --start-lib and --end-lib may not nest in GNU-mode links either.
#[test]
fn gnu_libraries_may_not_nest() {
    for argv in [&["--end-lib", "a.o"][..], &["--start-lib", "--start-lib", "a.o", "--end-lib", "--end-lib"]] {
        assert!(parsed("ld.bfd", argv).is_err(), "{argv:?}");
    }
    assert!(parsed("ld.bfd", &["--start-group", "--start-lib", "a.o", "--end-lib", "--end-group"]).is_ok());
}

/// GNU ld's --thumb-entry wins over -e in either order.
#[test]
fn thumb_entry_overrides_entry() {
    for argv in [&["--thumb-entry=tf", "-e", "af", "a.o"][..], &["-e", "af", "--thumb-entry", "tf", "a.o"]] {
        let args = parsed("ld.bfd", argv).unwrap();
        assert_eq!((args.common.entry.text(), args.common.thumb_entry.as_deref()), ("tf", Some("tf")), "{argv:?}");
    }
}
