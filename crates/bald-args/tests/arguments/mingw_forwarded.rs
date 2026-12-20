use bald_args_types::Args;
use std::ops::ControlFlow;

fn parse<'a>(flags: &[&'a str]) -> Args<'a> {
    let ControlFlow::Continue(args) =
        crate::support::driver("ld.lld", ["-m", "i386pep"].into_iter().chain(flags.iter().copied()).chain(["input.o"]))
            .unwrap()
    else {
        panic!("unexpected print request")
    };
    args
}

#[test]
fn mingw_undefined_globs_are_pe_archive_roots() {
    for flags in [["--undefined-glob=plugin_*", "--undefined-glob=literal"], ["--undefined-glob", "plugin_*"]] {
        let args = parse(&flags);
        assert_eq!(args.pe.include_glob.first().map(String::as_str), Some("plugin_*"));
        assert!(args.elf.dynamic.undefined_glob.is_empty());
    }
}

#[test]
fn forwarded_options_follow_mingw_defaults_and_translated_options() {
    for flags in [&["--Xlink=-debug:none"][..], &["--Xlink=-debug:none", "-S"], &["-S", "--Xlink=-debug:none"]] {
        let args = parse(flags);
        assert!(args.common.strip_all && !args.common.strip_debug);
    }
    for flags in [
        &["-S", "--Xlink=-debug:dwarf"][..],
        &["--Xlink=-debug:dwarf", "-s"],
        &["--Xlink=-debug:none", "--Xlink=-debug:dwarf", "-s"],
    ] {
        let args = parse(flags);
        assert!(!args.common.strip_all && !args.common.strip_debug);
        assert!(args.pe.debug_dwarf && args.pe.debug_symtab);
    }
    let args = parse(&["--Xlink=/?DEBUG:none"]);
    assert!(args.common.strip_all && !args.common.strip_debug);
    let args = parse(&["--Xlink=-highentropyva:no", "--high-entropy-va"]);
    assert!(!args.pe.header.high_entropy_va);
    let args = parse(&["--Xlink=-guard:no", "--guard-cf"]);
    assert!(!args.pe.guard_cf && !args.pe.guard_longjmp);
    let args = parse(&["--Xlink=-debug:symtab"]);
    assert!(!args.common.strip_all && !args.common.strip_debug);
    assert!(args.pe.debug_dwarf && args.pe.debug_symtab);
}

#[test]
fn forwarded_inputs_and_backend_options_reach_their_parsers() {
    let args = parse(&["--Xlink=extra.o", "--Xlink=-mllvm:-time-passes"]);
    assert_eq!(args.common.llvm_options, ["-time-passes"]);
    let inputs: Vec<_> = args
        .common
        .inputs
        .iter()
        .filter_map(|input| match &input.kind {
            bald_args_common::InputKind::File(path) => Some(path.as_ref()),
            bald_args_common::InputKind::NativeFile(_)
            | bald_args_common::InputKind::ScriptFile(_)
            | bald_args_common::InputKind::Lib(_)
            | bald_args_common::InputKind::Framework(_) => None,
        })
        .collect();
    assert_eq!(inputs, ["input.o", "extra.o"]);
}

#[test]
fn incomplete_coff_spellings_cannot_replace_operands() {
    for name in ["base", "threads", "osversion", "subsystem", "order", "machine"] {
        for prefix in ["-", "-?"] {
            let word = format!("{prefix}{name}");
            // Unknown dash options are ignored. They cannot replace
            // an earlier bad operand or create an error on their own.
            assert!(crate::support::driver("lld-link", ["a.obj", &word]).is_ok(), "{word}");
            parse(&["--Xlink", &word]);
            let bad = format!("--Xlink=/{name}:bad");
            let args = ["-m", "i386pep", "a.obj", &bad, "--Xlink", &word];
            assert!(crate::support::driver("ld.lld", args).is_err(), "{word}");
        }
    }
    let dash = parse(&["--Xlink=-"]);
    assert!(matches!(&dash.common.inputs[1].kind, bald_args_common::InputKind::File(path) if path == "-"));
    for word in ["/base", "/?base"] {
        // Without a colon these are input paths. A later assignment
        // cannot make a missing input go away.
        let args = ["-m", "i386pep", "a.obj", "--Xlink", word, "--Xlink=/base:0x140000000"];
        assert!(crate::support::driver("ld.lld", args).is_err(), "{word}");
    }
}

#[test]
fn forwarded_options_replace_translated_values_in_either_argv_order() {
    for (translated, forwarded) in [
        ("--image-base=bad", "--Xlink=/base:0x150000000"),
        ("--section-alignment=bad", "--Xlink=/align:8192"),
        ("--file-alignment=bad", "--Xlink=/filealign:1024"),
        ("--threads=bad", "--Xlink=/threads:2"),
        ("--subsystem=bad", "--Xlink=/subsystem:windows,5.3"),
        ("--major-subsystem-version=bad", "--Xlink=/subsystem:windows,5.3"),
        ("--minor-subsystem-version=bad", "--Xlink=/subsystem:windows,5.3"),
        ("--major-os-version=bad", "--Xlink=/osversion:6.2"),
        ("--minor-os-version=bad", "--Xlink=/osversion:6.2"),
    ] {
        let effects = |args: Args<'_>| {
            let header = args.pe.header;
            (
                args.common.image_base,
                header.section_alignment,
                header.file_alignment,
                args.common.threads,
                args.pe.subsystem,
                header.subsystem_version,
                header.os_version,
            )
        };
        // Any standalone subsystem component also makes MinGW emit
        // /osversion:6.0. Overriding /subsystem leaves that request intact.
        let expected = if translated.contains("-subsystem-version=") {
            effects(parse(&["--Xlink=/osversion:6.0", forwarded]))
        } else {
            effects(parse(&[forwarded]))
        };
        for flags in [[translated, forwarded], [forwarded, translated]] {
            assert_eq!(effects(parse(&flags)), expected, "{flags:?}");
        }
    }
    for (bad, unrelated) in [
        ("--error-limit=bad", "--Xlink=/errorlimit:1"),
        ("--icf=bad", "--Xlink=/opt:icf"),
        ("--major-os-version=bad", "--Xlink=/subsystem:windows"),
        ("--image-base=bad", "--Xlink=/filealign:512"),
        ("--Xlink=/unknown:bad", "--Xlink=/threads:2"),
    ] {
        assert!(crate::support::driver("ld.lld", ["-m", "i386pep", "a.obj", bad, unrelated]).is_err(), "{bad}");
    }
}

#[test]
fn forwarded_pdb_page_size_is_only_read_with_a_pdb() {
    assert!(parse(&["--pdb=x.pdb"]).pe.debug);
    parse(&["--Xlink=/pdbpagesize:bad"]);
    for options in [
        ["--Xlink=/pdbpagesize:bad", "--Xlink=/pdb:only.pdb", "--Xlink=/debug:dwarf"],
        ["--Xlink=/pdbpagesize:bad", "--pdb=x.pdb", "--Xlink=-?debug:none"],
    ] {
        assert!(parse(&options).pe.pdb.is_none());
    }
    assert!(
        crate::support::driver("ld.lld", ["-m", "i386pep", "a.obj", "--Xlink=/pdbpagesize:bad", "--pdb=x.pdb"])
            .is_err()
    );
}

#[test]
fn mingw_selects_each_version_component_before_converting_its_value() {
    for (flags, expected) in [
        (["--major-subsystem-version=bad", "--subsystem=windows:7.3"], (7, 3)),
        (["--minor-subsystem-version=bad", "--subsystem=windows:7.0"], (7, 0)),
        (["--subsystem=windows:bad.2", "--major-subsystem-version=8"], (8, 2)),
        (["--subsystem=windows:7.bad", "--minor-subsystem-version=3"], (7, 3)),
        (["--subsystem=windows:bad", "--subsystem=console"], (6, 0)),
    ] {
        assert_eq!(parse(&flags).pe.header.subsystem_version, expected, "{flags:?}");
    }
    for flag in ["--subsystem=default:7.2", "--subsystem=console,7.2"] {
        let header = parse(&[flag]).pe.header;
        assert_eq!(header.subsystem_version, (7, 2));
        assert_eq!(header.os_version, (7, 2));
    }
    let args = parse(&["-subsystem", "bad:7.2", "--subsystem", "console", "--major-os-version", "8"]);
    assert_eq!(args.pe.header.subsystem_version, (7, 2));
    assert_eq!(args.pe.header.os_version, (8, 0));
    for flags in [
        &["--major-subsystem-version=bad", "--subsystem=windows"][..],
        &["--minor-subsystem-version=bad", "--subsystem=windows:7"],
        &["--subsystem=bad", "--major-subsystem-version=8"],
        &["--subsystem=windows:bad", "--subsystem=console", "--major-os-version=8"],
        &["--major-os-version=bad", "--minor-os-version=8"],
        &["--Xlink=/subsystem:console", "--subsystem"],
    ] {
        let args = ["-m", "i386pep", "input.o"].into_iter().chain(flags.iter().copied());
        assert!(crate::support::driver("ld.lld", args).is_err(), "{flags:?}");
    }
}

#[test]
fn forwarded_mapinfo_accumulates_but_only_with_a_map() {
    for bad in ["--Xlink=/mapinfo:bad", "--Xlink=/mapinfo:"] {
        parse(&[bad, "--Xlink=/mapinfo:exports"]);
        let args = ["-m", "i386pep", "input.o", bad, "--Xlink=/mapinfo:exports", "--Xlink=/map"];
        assert!(crate::support::driver("ld.lld", args).is_err());
    }
}

#[test]
fn only_the_winning_order_file_is_a_link_input() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("order.txt");
    std::fs::write(&path, "hot\n").unwrap();
    let good = format!("/order:@{}", path.display());
    let bad = format!("/order:@{}", dir.path().join("missing").display());
    let args = parse(&["--Xlink", &bad, "--Xlink", &good]);
    assert_eq!(args.pe.order, ["hot"]);
    assert_eq!(args.common.aux_files, [path]);
    let reversed = ["-m", "i386pep", "a.obj", "--Xlink", &good, "--Xlink", &bad];
    assert!(crate::support::driver("ld.lld", reversed).is_err());
}
