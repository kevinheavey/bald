use bald_wasm_args::parse_detected;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

const CATALOG: &str = include_str!("../data/input-roles.txt");

thread_local! {
    static OBSERVED: RefCell<Option<Vec<PathBuf>>> = const { RefCell::new(None) };
}

fn probe(_: &bald_par::Par, paths: &mut dyn Iterator<Item = &Path>) -> bool {
    OBSERVED.set(Some(paths.map(Path::to_owned).collect()));
    false
}

fn inputs(words: &[&str]) -> Vec<PathBuf> {
    assert!(bald_test_support_par::par(|par| parse_detected(par, words, false, probe)).is_none());
    OBSERVED.take().expect("format detection must visit the actual parsed inputs")
}

fn catalog() -> impl Iterator<Item = (&'static str, bool)> {
    CATALOG.lines().filter(|line| !line.starts_with('#')).map(|line| {
        let (role, name) = line.split_once(' ').unwrap();
        (
            name,
            match role {
                "value" => true,
                "single" => false,
                _ => panic!("{line}"),
            },
        )
    })
}

#[test]
fn wasm_parser_and_early_scans_agree_with_every_declared_operand_role() {
    for (name, takes) in catalog() {
        assert_eq!(bald_args_spelling::wasm::separate_value(name), takes, "{name}");
        for word in ["marker.o", "--", "--whole-archive", "-o"] {
            let actual = inputs(&["anchor.o", name, word, "tail.o"]);
            let expected: &[&str] = match (takes, word) {
                (false, "marker.o") => &["anchor.o", "marker.o", "tail.o"],
                (false, "-o") => &["anchor.o"],
                _ => &["anchor.o", "tail.o"],
            };
            assert_eq!(actual, expected.iter().map(PathBuf::from).collect::<Vec<_>>(), "{name} {word}");
        }
        for suffix in ["=", "=--", "=a=b", "=λ"] {
            let joined = format!("{name}{suffix}");
            assert!(!bald_args_spelling::wasm::separate_value(&joined));
            assert_eq!(
                inputs(&["anchor.o", &joined, "tail.o"]),
                [Path::new("anchor.o"), Path::new("tail.o")],
                "{joined}"
            );
        }
    }
}

// The expected roles above are maintained independently of the parser. A
// newly named dispatch arm or spelling alias must enter the inventory.
#[test]
fn every_named_wasm_handler_and_alias_has_an_operand_contract() {
    let names: BTreeSet<_> = catalog().map(|(name, _)| name).collect();
    let parser = include_str!("../../src/lib.rs").split_once("match key {").unwrap().1;
    // Only scan alias normalization. The inline-value rejection table also
    // contains spellings without a handler, such as --no-export-memory.
    let spelling = include_str!("../../src/spelling.rs").split_once("fn flag_only(").unwrap().0;
    let (table, _) = spelling.split_once("];").unwrap();
    for line in parser
        .lines()
        .take_while(|line| !line.contains("unsupported WebAssembly option"))
        .filter_map(|line| {
            line.trim_start().starts_with('"').then(|| line.split_once("=>")).flatten().map(|(keys, _)| keys)
        })
        .chain(spelling.lines())
    {
        for name in line.split('"').skip(1).step_by(2).filter(|s| s.starts_with('-') && *s != "--") {
            assert!(names.contains(name), "unclassified {name}");
        }
    }
    for name in table.split('"').skip(1).step_by(2).filter(|s| s.starts_with("--")) {
        assert!(names.contains(&name[1..]), "unclassified alias for {name}");
    }
}

const JOINED_PREFIXES: &[&str] = &["-o", "-O", "-e", "-z", "-m", "-L", "-l", "-u", "-y", "--lto-O", "--lto-CGO"];

#[test]
fn joined_prefixes_unknown_options_and_the_separator_preserve_file_roles() {
    for line in include_str!("../../src/lib.rs").lines() {
        if let Some((_, rest)) = line.split_once("_ if arg.starts_with(\"") {
            let prefix = rest.split_once('"').unwrap().0;
            assert!(JOINED_PREFIXES.contains(&prefix), "unclassified joined prefix {prefix}");
        }
    }
    for option in JOINED_PREFIXES {
        for suffix in ["3", "-Bstatic", "λ"] {
            let joined = format!("{option}{suffix}");
            assert!(!bald_args_spelling::wasm::separate_value(&joined));
            assert_eq!(inputs(&["a.o", &joined, "b.o"]), [Path::new("a.o"), Path::new("b.o")], "{joined}");
        }
    }
    assert_eq!(
        inputs(&["a.o", "--unknown-option", "--", "-o", "--"]),
        [Path::new("a.o"), Path::new("-o"), Path::new("--")]
    );
    for args in [&["--unknown-option", "a.o"][..], &["a.o", "-o"][..], &["a.o", "--page-size"][..]] {
        assert!(bald_wasm_args::parse(args, false).is_err(), "{args:?}");
    }
}

#[test]
fn format_probe_ignores_native_binary_inputs_but_wasm_still_rejects_the_option() {
    let keep = [Path::new("first"), Path::new("last")];
    for (start, end) in [
        (&["-b", "binary"][..], &["-b", "elf"][..]),
        (&["--format", "binary"], &["--format=default"]),
        (&["--format=binary"], &["--format", "elf"]),
        (&["-bbinary"], &["-bdefault"]),
    ] {
        let mut args = vec!["first"];
        args.extend_from_slice(start);
        args.extend_from_slice(&["data", "-b", "binary", "more"]);
        args.extend_from_slice(end);
        args.extend_from_slice(&["last", "--bad-flag"]);
        assert_eq!(inputs(&args), keep);
        let error = bald_wasm_args::parse(&args[..args.len() - 1], false).err().expect("invalid Wasm input format");
        assert!(error.to_string().contains(start[0]), "{args:?}: {error}");
    }
    assert_eq!(inputs(&["first", "-b", "binary", "--", "data", "-belf"]), [Path::new("first")]);
    assert_eq!(
        inputs(&["--entry", "-bbinary", "first", "--", "-bbinary"]),
        [Path::new("first"), Path::new("-bbinary")]
    );
}

#[test]
fn library_only_detection_uses_each_inputs_search_mode() {
    let dir = std::env::temp_dir().join(format!("bald-wasm-probe-libraries-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let archive = dir.join("libpick.a");
    let shared = dir.join("libpick.so");
    std::fs::write(&archive, []).unwrap();
    std::fs::write(&shared, []).unwrap();
    let words = ["-lpick", "-Bstatic", "-lpick", "--library", ":libpick.a", "--shared", "-L", dir.to_str().unwrap()];
    assert_eq!(inputs(&words), [shared, archive.clone(), archive]);
    std::fs::remove_dir_all(dir).unwrap();
}
