use bald_args_common::InputKind;
use bald_args_diagnostics::Diagnostics;
use bald_args_parser::parse_options;
use bald_args_pe_gnu::ParserDriver;
use std::ops::ControlFlow;
use std::path::Path;

#[test]
fn gnu_operand_ownership_and_scopes_reach_the_input_records() {
    let selected = ParserDriver::select(Some("ld.bfd".as_ref()), &[], false, None);
    // (tokens, sets static search). An option-looking operand must never
    // affect search; GNU's one-dash -output is -o with an attached value.
    let events: &[(&[&str], Option<bool>)] = &[
        (&["-Bstatic"], Some(true)),
        (&["--call_shared"], Some(false)),
        (&["--entry", "-Bstatic"], None),
        (&["-o", "--"], None),
        (&["--output=-Bstatic"], None),
        (&["-output"], None),
        (&["--library-path", "-Bstatic"], None),
        (&["-L--"], None),
        (&["--threads", "2"], None),
        (&["--outpu=-Bdynamic"], None),
    ];
    for &(prefix, outer) in events {
        for &(inner, nested) in events {
            for &(later, last) in events {
                let argv: Vec<_> = prefix
                    .iter()
                    .copied()
                    .chain(["a.o", "--push-state", "--whole-archive", "--as-needed"])
                    .chain(inner.iter().copied())
                    .chain(["--library", "-Bdynamic", "--pop-state"])
                    .chain(later.iter().copied())
                    .chain(["-l:final.a", "--", "-Bstatic", "ignored.o"])
                    .collect();
                let parsed = parse_options(
                    &Diagnostics::default(),
                    (None, Default::default(), selected),
                    Default::default(),
                    None,
                    None,
                    None,
                    (&argv, bald_args_parse_macho::dylib_versions::Target::Options, None),
                )
                .unwrap_or_else(|error| panic!("{argv:?}: {error}"));
                let ControlFlow::Continue(state) = parsed else { panic!("{argv:?}") };
                let records = &state.input.inputs;
                assert_eq!(records.len(), 3, "{argv:?}");
                assert!(matches!(&records[0].kind, InputKind::File(s) if s == "a.o"));
                assert!(matches!(&records[1].kind, InputKind::Lib(s) if s == "-Bdynamic"));
                assert!(matches!(&records[2].kind, InputKind::Lib(s) if s == ":final.a"));
                let modes = [outer, nested.or(outer), last.or(outer)];
                for (i, record) in records.iter().enumerate() {
                    assert_eq!(record.link_static, modes[i].unwrap_or(false), "{argv:?}");
                    assert_eq!((record.whole_archive, record.as_needed), (i == 1, i == 1), "{argv:?}");
                }
                let dirs: Vec<_> = [prefix, inner, later]
                    .into_iter()
                    .filter_map(|e| match e {
                        ["--library-path", s] => Some(Path::new(s)),
                        ["-L--"] => Some(Path::new("--")),
                        _ => None,
                    })
                    .collect();
                assert!(state.input.lib_dirs.iter().map(|p| p.as_path()).eq(dirs), "{argv:?}");
            }
        }
    }
}

#[test]
fn gnu_catalog_scans_match_the_inputs_emitted_by_successful_parses() {
    use bald_driver_options::scan::Options;
    use std::collections::BTreeSet;
    // Include Bald's extra value-taking switches and LLD aliases accepted
    // by this parser, as well as GNU ld's own inventory.
    let mut spellings = BTreeSet::new();
    for line in include_str!("../../bald-args-spelling/src/gnu-options.txt").lines().filter(|l| !l.starts_with('#')) {
        let (name, _) = line.split_once(' ').unwrap();
        for prefix in ["-", "--"] {
            spellings.insert(format!("{prefix}{name}"));
        }
    }
    for table in [
        include_str!("../../bald-driver-options/src/native.txt"),
        include_str!("../../bald-driver-options/src/elf.txt"),
    ] {
        for line in table.lines().filter(|l| !l.starts_with('#')) {
            let (_, name) = line.split_once(' ').unwrap();
            spellings.insert(name.to_owned());
        }
    }
    for line in include_str!("../../bald-args-spelling/src/parsed-options.txt").lines().filter(|s| !s.starts_with('#'))
    {
        let (kind, name) = line.split_once(' ').unwrap();
        spellings.insert(format!("-{name}"));
        if kind == "long" {
            spellings.insert(format!("--{name}"));
        }
    }
    let selected = ParserDriver::select(Some("ld.bfd".as_ref()), &[], false, None);
    let diagnostics = Diagnostics::default();
    diagnostics.silence();
    let mut disagreements = Vec::new();
    for spelling in spellings {
        // Numeric, file-like and switch-like operands cover different valid
        // option grammars. An error or information request yields no inputs.
        for value in ["7", "8", "full", "old;new", "probe.o", "-Bstatic"] {
            let words = ["first.o", &spelling, value, "last.o"];
            let parsed = parse_options(
                &diagnostics,
                (None, Default::default(), selected),
                Default::default(),
                None,
                None,
                None,
                (&words, bald_args_parse_macho::dylib_versions::Target::Options, None),
            );
            let Ok(ControlFlow::Continue(state)) = parsed else { continue };
            let follows = Options::new(&words, selected.grammar()).find(|(word, _)| *word == spelling).unwrap().1;
            let direct: Vec<_> =
                state.input.inputs.iter().filter(|r| r.direct).filter_map(|r| r.kind.file_path()).collect();
            let expected: &[&str] = if follows.is_empty() && value != "-Bstatic" {
                &["first.o", value, "last.o"]
            } else {
                &["first.o", "last.o"]
            };
            if direct != expected {
                disagreements.push(format!("{words:?}: expected {expected:?}, got {direct:?}"));
            }
            if value == "-Bstatic"
                && spelling != "-Bstatic"
                && follows.is_empty()
                && !state.input.inputs.last().unwrap().link_static
            {
                disagreements.push(format!("{words:?}: expected static search"));
            }
        }
    }
    assert!(disagreements.is_empty(), "{}", disagreements.join("\n"));
}

#[test]
fn a_single_dash_names_a_file() {
    for program in ["ld.bfd", "ld", "ld.lld", "ld64.lld", "lld-link", "bald"] {
        let selected = ParserDriver::select(Some(program.as_ref()), &[], false, None);
        let words = ["first.o", "-", "last.o"];
        let parsed = parse_options(
            &Diagnostics::default(),
            (None, Default::default(), selected),
            Default::default(),
            None,
            None,
            None,
            (&words, bald_args_parse_macho::dylib_versions::Target::Options, None),
        );
        let Ok(ControlFlow::Continue(state)) = parsed else { panic!("{program}") };
        let files: Vec<_> = state.input.inputs.iter().filter_map(|input| input.kind.file_path()).collect();
        assert_eq!(files, words, "{program}");
    }
}

#[test]
fn gnu_ld_reads_lldmingw_as_a_library() {
    for (program, library) in [("ld.bfd", true), ("bald", false), ("lld-link", false)] {
        let selected = ParserDriver::select(Some(program.as_ref()), &[], false, None);
        let parsed = parse_options(
            &Diagnostics::default(),
            (None, Default::default(), selected),
            Default::default(),
            None,
            None,
            None,
            (&["-lldmingw"], bald_args_parse_macho::dylib_versions::Target::Options, None),
        );
        let Ok(ControlFlow::Continue(state)) = parsed else { panic!("{program}") };
        assert_eq!(state.pe.lld_mingw, !library, "{program}");
        assert_eq!(
            state.input.inputs.iter().any(|input| matches!(&input.kind, InputKind::Lib(name) if name == "ldmingw")),
            library,
            "{program}"
        );
    }
}
