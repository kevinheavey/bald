use bald_wasm_args::parse;
use std::collections::{BTreeMap, BTreeSet};

const EFFECTS: &str = include_str!("../data/option-effects.txt");
const ROLES: &str = include_str!("../data/input-roles.txt");

#[test]
fn every_named_spelling_has_one_primary_effect() {
    let names: BTreeSet<_> =
        ROLES.lines().filter(|line| !line.starts_with('#')).map(|line| line.split_once(' ').unwrap().1).collect();
    let mut classified = BTreeMap::new();
    let mut effects = BTreeSet::new();
    for line in EFFECTS.lines().filter(|line| !line.starts_with('#')) {
        let (effect, spellings) = line.split_once(' ').unwrap();
        assert!(effects.insert(effect), "duplicate effect {effect}");
        for name in spellings.split_whitespace() {
            assert_eq!(classified.insert(name, effect), None, "duplicate spelling {name}");
        }
    }
    assert_eq!(classified.into_keys().collect::<BTreeSet<_>>(), names);
}

#[test]
fn entry_and_gc_conflicts_obey_the_error_budget_in_backend_order() {
    let entry = "entry point specified for relocatable output file";
    let gc = "-r and --gc-sections may not be used together";
    let truncated = "too many errors emitted, stopping now (use -error-limit=0 to see all errors)";
    for flags in [["--entry=f", "--gc-sections"], ["--gc-sections", "--entry=f"]] {
        for (limit, second) in [("0", gc), ("1", truncated), ("2", gc)] {
            let argv = ["-r", "-o", "out", "input.o", flags[0], flags[1], "--error-limit", limit];
            let error = parse(&argv, false).err().expect("multiple incompatible requests must fail");
            assert_eq!(error.to_string(), format!("{entry}\n{second}"), "{argv:?}");
        }
    }
}

#[test]
fn worker_diagnostics_reach_the_same_budget_as_entry_conflicts() {
    let argv = [
        "-r",
        "-o",
        "out",
        "input.o",
        "--entry=f",
        "--thinlto-jobs=bad",
        "--compress-relocations",
        "--lto-partitions=0",
    ];
    let expected = [
        "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all",
        "--lto-partitions: number of threads must be > 0",
        "--thinlto-jobs: invalid job count: bad",
        "entry point specified for relocatable output file",
        "-r -and --compress-relocations may not be used together",
    ];
    for limit in 0..=expected.len() + 1 {
        let flag = format!("--error-limit={limit}");
        let words = [&argv[..], &[flag.as_str()]].concat();
        let error = parse(&words, false).err().expect("conflicting link requests must fail");
        let mut lines = expected[..if limit == 0 { expected.len() } else { limit.min(expected.len()) }].to_vec();
        if limit != 0 && limit < expected.len() {
            lines.push("too many errors emitted, stopping now (use -error-limit=0 to see all errors)");
        }
        assert_eq!(error.to_string(), lines.join("\n"), "{words:?}");
    }
}
