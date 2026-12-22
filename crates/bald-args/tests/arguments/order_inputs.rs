use crate::support::{driver, parsed::parsed};

#[test]
fn only_the_winning_graph_is_opened_and_hashed() {
    let dir = tempfile::tempdir().unwrap();
    let good = dir.path().join("graph");
    let bad = dir.path().join("bad");
    let missing = dir.path().join("missing");
    std::fs::write(&good, "a b 12\n").unwrap();
    std::fs::write(&bad, "not an edge\n").unwrap();
    for (program, prefix, key) in [
        ("ld.lld", &["a.o"][..], "--call-graph-ordering-file="),
        ("lld-link", &["a.obj"], "/call-graph-ordering-file:"),
        ("ld.lld", &["-m", "i386pep", "a.obj"], "--Xlink=-?call-graph-ordering-file:"),
    ] {
        let graph = |p: &std::path::Path| format!("{key}{}", p.display());
        let win = graph(&good);
        let parse = |words: &[&str]| {
            let args = [prefix, words].concat();
            parsed(program, &args).map(|args| {
                assert_eq!(args.common.aux_files, std::slice::from_ref(&good));
                assert_eq!(args.elf.optimization.call_graph_order.len(), 1);
                args.elf.dynamic.aux_hash
            })
        };
        let expected = parse(&[&win]).unwrap();
        for lose in [graph(&missing), graph(&bad), key.to_owned()] {
            assert_eq!(parse(&[&lose, &win]).unwrap(), expected, "{program} {key}");
            assert!(parse(&[&win, &lose]).is_err(), "{program} {key}");
        }
    }
}

#[test]
fn only_the_winning_symbol_list_is_opened_and_hashed() {
    let dir = tempfile::tempdir().unwrap();
    let good = dir.path().join("order");
    let missing = dir.path().join("missing");
    std::fs::write(&good, "hot\ncold\n").unwrap();
    let path = good.to_str().unwrap();
    let absent = missing.to_str().unwrap();
    // lld-link needs the selected list before it resolves incremental linking.
    let ignored = format!("/order:@{absent}");
    let active = format!("/order:@{path}");
    for (incremental, warning) in [("/debug", false), ("/incremental", true)] {
        let coff = parsed("lld-link", &[incremental, &ignored, &active, "a.obj"]).unwrap();
        assert_eq!(coff.common.aux_files, std::slice::from_ref(&good));
        assert!(!coff.elf.linking.incremental);
        assert_eq!(coff.pe.incremental_ignored.is_some_and(|message| message.contains("/order")), warning);
    }
    let losing = format!("--symbol-ordering-file={absent}");
    let elf = parsed("ld.lld", &[&losing, "--symbol-ordering-file", path, "a.o"]).unwrap();
    assert_eq!(elf.common.aux_files, std::slice::from_ref(&good));
    assert!(elf.elf.layout.symbol_order.iter().eq([b"hot".as_slice(), b"cold"]));
    assert!(parsed("ld.lld", &["--symbol-ordering-file", path, &losing, "a.o"]).is_err());
    let macho = |a, b| parsed("ld64.lld", &["-order_file", a, "-order_file", b, "-arch", "x86_64", "a.o"]);
    let selected = macho(absent, path).unwrap();
    assert_eq!(selected.common.aux_files, std::slice::from_ref(&good));
    assert_eq!(selected.macho.order_file.unwrap()[0].as_bytes(), b"hot");
    assert!(macho(path, absent).is_err());
    let cleared = macho(absent, "").unwrap();
    assert!(cleared.macho.order_file.is_none() && cleared.common.aux_files.is_empty());
}

#[test]
fn conflicts_depend_on_options_even_for_empty_and_missing_files() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("empty");
    for empty in [false, true] {
        if empty {
            std::fs::write(&path, "").unwrap();
        }
        for (program, symbols, graph) in [
            ("ld.lld", "--symbol-ordering-file=", "--call-graph-ordering-file="),
            ("lld-link", "/order:@", "/call-graph-ordering-file:"),
        ] {
            let order = format!("{symbols}{}", path.display());
            let call_graph = format!("{graph}{}", path.display());
            for (a, b) in [(&order, &call_graph), (&call_graph, &order)] {
                let error = parsed(program, &["a.o", a, b, a]).err().expect("conflicting ordering files");
                assert!(error.contains("may not be used together"), "{program}: {error}");
            }
        }
    }
}

#[test]
fn disabled_graphs_are_not_inputs_but_still_conflict_with_symbol_lists() {
    for (program, graph, off, on, order) in [
        (
            "ld.lld",
            "--call-graph-ordering-file=missing",
            "--no-call-graph-profile-sort",
            "--call-graph-profile-sort=hfsort",
            "--symbol-ordering-file=also-missing",
        ),
        (
            "lld-link",
            "/call-graph-ordering-file:missing",
            "/call-graph-profile-sort:no",
            "/call-graph-profile-sort",
            "/order:@also-missing",
        ),
    ] {
        for (first, last) in [(graph, off), (off, graph)] {
            let args = parsed(program, &["a.o", first, last]).unwrap();
            assert!(args.common.aux_files.is_empty());
            assert!(!args.elf.optimization.call_graph_order_file);
            assert!(parsed(program, &["a.o", first, last, on]).is_err());
            let error = parsed(program, &["a.o", first, last, order]).err().expect("conflicting order files");
            assert!(error.contains("may not be used together"), "{program}: {error}");
        }
    }
}

#[test]
fn information_only_requests_skip_ordering_files() {
    for (program, words) in [
        ("ld.lld", &["--call-graph-ordering-file=missing", "--help"][..]),
        ("ld.lld", &["--symbol-ordering-file=missing", "--version"]),
        ("lld-link", &["/call-graph-ordering-file:missing", "/help"]),
        ("ld64.lld", &["-order_file", "missing", "-help"]),
    ] {
        assert!(driver(program, words.iter().copied()).unwrap().is_break(), "{program} {words:?}");
    }
}

#[test]
fn macho_legacy_section_lists_append_after_the_last_global_order() {
    let dir = tempfile::tempdir().unwrap();
    let global = dir.path().join("global");
    let section = dir.path().join("section");
    std::fs::write(&global, "_first\n").unwrap();
    std::fs::write(&section, "_second\n").unwrap();
    let args = parsed(
        "ld64.lld",
        &[
            "-arch",
            "x86_64",
            "-sectorder",
            "__TEXT",
            "__text",
            "superseded",
            "-order_file",
            global.to_str().unwrap(),
            "-sectorder",
            "__TEXT",
            "__text",
            section.to_str().unwrap(),
            "a.o",
        ],
    )
    .unwrap();
    assert_eq!(args.common.aux_files, [global.clone(), section.clone()]);
    let order = args.macho.order_file.unwrap();
    assert_eq!(order.iter().map(|name| name.as_bytes()).collect::<Vec<_>>(), [b"_first".as_slice(), b"_second"]);
}
