//! Regression tests from a third audit against GNU ld 2.44 and LLD 23.

use bald_args::parse_with_diagnostics_and_program;
use bald_args_common::InputKind;
use bald_args_diagnostics::Diagnostics;
use bald_args_targets::TargetOption;
use bald_args_types::Args;
use std::ffi::OsStr;
use std::ops::ControlFlow;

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

/// lld 23 takes `--lto=default` (no unified-LTO request) beside `full` and
/// `thin`; Bald refused it as "unknown LTO mode: default".
#[test]
fn lld_lto_default_mode_is_accepted() {
    for argv in [&["a.o", "--lto=default"][..], &["a.o", "--lto=thin", "--lto=default"]] {
        let args = parsed("ld.lld", argv).unwrap_or_else(|error| panic!("{argv:?}: {error:#}"));
        assert!(args.elf.linking.plugin_opts.is_empty(), "{argv:?}");
    }
}

/// lld spells `--lto-O` with two dashes only, so `-lto-O2` is `-l to-O2`,
/// as `-lto-emit-asm` already is. Bald read it as an LTO level (it was
/// fixed for ld64.lld only). GNU ld has no such option.
#[test]
fn one_dash_lto_o_is_a_library() {
    for program in ["ld.lld", "ld", "ld.bfd"] {
        let args = parsed(program, &["a.o", "-lto-O2"]).unwrap();
        assert!(files(&args).contains(&"to-O2"), "{program}: {:?}", files(&args));
        let args = parsed(program, &["a.o", "-lto-Os"]).unwrap();
        assert!(files(&args).contains(&"to-Os"), "{program}: {:?}", files(&args));
    }
}

/// lld's `--no-lto-*` negations that select its defaults: lld links with
/// them; Bald refused them as "not implemented".
#[test]
fn lld_default_lto_negations_are_accepted() {
    for argv in [
        &["a.o", "--no-lto-basic-block-address-map"][..],
        &["a.o", "--lto-basic-block-address-map", "--no-lto-basic-block-address-map"],
        &["a.o", "--no-lto-validate-all-vtables-have-type-infos"],
    ] {
        let args = parsed("ld.lld", argv).unwrap_or_else(|error| panic!("{argv:?}: {error:#}"));
        assert!(args.elf.linking.plugin_opts.is_empty(), "{argv:?}");
    }
}

/// lld applies the sysroot to `=` only in `-L` and in script `INPUT`/`GROUP`;
/// a command-line input `=/usr/lib/liba.so` or `$SYSROOT/...` is a literal
/// path. Bald rewrote it (it was fixed for ld64.lld only). GNU ld does
/// rewrite it.
#[test]
fn lld_takes_sysroot_prefixed_inputs_as_written() {
    let argv = ["--sysroot=/r", "m.o", "=/usr/lib/liba.so", "$SYSROOT/usr/lib/libb.so"];
    let gnu = parsed("ld.bfd", &argv).unwrap();
    assert!(files(&gnu).contains(&"/r/usr/lib/liba.so"), "{:?}", files(&gnu));
    for program in ["ld.lld", "ld"] {
        let args = parsed(program, &argv).unwrap();
        let inputs = files(&args);
        assert!(inputs.contains(&"=/usr/lib/liba.so"), "{program}: {inputs:?}");
        assert!(inputs.contains(&"$SYSROOT/usr/lib/libb.so"), "{program}: {inputs:?}");
    }
}

/// lld finds a `-T` script through `-L=dir` (the sysroot's `dir`), as it
/// finds a library; Bald searched the unexpanded `=dir` and failed with
/// "cannot read linker script".
#[test]
fn lld_finds_scripts_through_sysroot_library_paths() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("root");
    std::fs::create_dir_all(root.join("s2")).unwrap();
    std::fs::write(root.join("s2/bald-audit-l2.ld"), "SECTIONS { .text 0x500000 : { *(.text) } }").unwrap();
    let sysroot = format!("--sysroot={}", root.display());
    for argv in [
        &["m.o", &sysroot, "-L=/s2", "-T", "bald-audit-l2.ld"][..],
        &["m.o", "-L", "=/s2", &sysroot, "-T", "bald-audit-l2.ld"],
        &["m.o", &sysroot, "--library-path==/s2", "-T", "bald-audit-l2.ld"],
    ] {
        if let Err(error) = parsed("ld.lld", argv) {
            panic!("{argv:?}: {error:#}");
        }
    }
}

/// Keep `never` for the RISC-V target check, but let the last policy win.
#[test]
fn lld_zicfilp_last_policy_wins() {
    for (argv, kept, never) in [
        (&["a.o", "-z", "zicfilp=never"][..], true, true),
        (&["a.o", "-z", "zicfilp=unlabeled", "-z", "zicfilp=never"], true, true),
        (&["a.o", "-z", "zicfilp=never", "-z", "zicfilp=unlabeled"], true, false),
        (&["a.o", "-z", "zicfilp=never", "-z", "zicfilp=implicit"], false, false),
    ] {
        let args = parsed("ld.lld", argv).unwrap();
        assert_eq!(args.elf.linking.target_options.contains(&TargetOption::Zicfilp), kept, "{argv:?}");
        assert_eq!(args.elf.linking.z_flags.cet.zicfilp_never, never, "{argv:?}");
    }
}

/// GNU ld for PE accepts its own output targets in `--oformat`; Bald
/// applied the ELF check ("not a format bald writes").
#[test]
fn mingw_oformat_takes_pe_targets() {
    for argv in [
        &["a.o", "--oformat=pei-x86-64"][..],
        &["a.o", "--oformat", "pei-x86-64"],
        &["-m", "i386pe", "a.o", "--oformat=pei-i386"],
    ] {
        if let Err(error) = parsed("x86_64-w64-mingw32-ld", argv) {
            panic!("{argv:?}: {error:#}");
        }
    }
}

/// GNU ld takes `--map` as the unique abbreviation of `--map-whole-files`
/// (ignored, for gold compatibility), as Bald already takes `--map-w`;
/// Bald refused it as "unknown flag: --map".
#[test]
fn gnu_map_abbreviates_map_whole_files() {
    for program in ["ld.bfd", "x86_64-w64-mingw32-ld"] {
        if let Err(error) = parsed(program, &["a.o", "--map"]) {
            panic!("{program}: {error:#}");
        }
    }
}

/// GNU ld takes any unique prefix of a long option, with one dash or two,
/// and that includes names Bald knows from other linkers: `-export` and
/// `--export` are `--export-dynamic` (Bald read `-export` as `-e xport`,
/// linking with the wrong entry and nothing exported), `-U` is `-Ur`, `-Q`
/// is `-Qy`, `--arch=` is `--architecture=` and `--dll` is `--dll-verbose`.
#[test]
fn gnu_unique_prefixes_include_names_of_other_linkers() {
    for argv in [&["-export", "a.o"][..], &["a.o", "-export"], &["--export", "a.o"]] {
        let args = parsed("ld.bfd", argv).unwrap_or_else(|error| panic!("{argv:?}: {error:#}"));
        assert!(args.elf.linking.export_dynamic, "{argv:?}");
        assert!(
            matches!(args.common.entry, bald_args_common::EntryPoint::DriverDefault),
            "{argv:?}: entry {}",
            args.common.entry.text()
        );
    }
    let args = parsed("ld.bfd", &["a.o", "-U"]).unwrap_or_else(|error| panic!("-U: {error:#}"));
    assert!(args.common.relocatable);
    for argv in [&["a.o", "-Q"][..], &["a.o", "--arch=i386:x86-64"], &["a.o", "--dll"]] {
        if let Err(error) = parsed("ld.bfd", argv) {
            panic!("{argv:?}: {error:#}");
        }
    }
}
