use bald_driver_options::{Driver, scan::operand_count};
use std::collections::{BTreeMap, BTreeSet};

fn rows(source: &str) -> impl Iterator<Item = (&str, &str)> {
    source.lines().filter(|line| !line.starts_with('#')).map(|line| line.split_once(' ').unwrap())
}

#[test]
fn every_parser_spelling_has_a_reviewed_ownership_rule() {
    let mut catalog = BTreeSet::new();
    for table in [
        include_str!("../src/macho.txt"),
        include_str!("../src/coff.txt"),
        include_str!("../src/mingw.txt"),
        include_str!("../src/elf.txt"),
        include_str!("../src/native.txt"),
    ] {
        catalog.extend(rows(table).map(|(_, word)| word.to_owned()));
    }
    for name in rows(include_str!("../../bald-args-spelling/src/gnu-options.txt"))
        .map(|(name, _)| name)
        .chain(rows(include_str!("../src/gnu-pe.txt")).map(|(_, name)| name))
    {
        catalog.extend([format!("-{name}"), format!("--{name}")]);
    }
    let mut extra = BTreeSet::new();
    // parsed_options.rs independently inventories names in the semantic handlers.
    for (kind, name) in rows(include_str!("../../bald-args-spelling/src/parsed-options.txt")) {
        let mut check = |word: String| {
            if !catalog.contains(&word) {
                extra.insert(word);
            }
        };
        check(format!("-{name}"));
        if kind == "long" {
            check(format!("--{name}"));
        }
    }
    extra.extend(raw_parser_spellings().difference(&catalog).cloned());
    let declared: BTreeMap<_, _> =
        rows(include_str!("data/extension-ownership.txt")).map(|(rule, word)| (word, rule)).collect();
    assert_eq!(
        extra,
        declared.keys().map(|s| s.to_string()).collect(),
        "classify new spellings in extension-ownership.txt"
    );
    for (word, rule) in declared {
        let counts: Vec<_> = rule.split('/').map(|n| n.parse::<usize>().unwrap()).collect();
        assert!(matches!(counts.len(), 1 | 4));
        for (i, driver) in [Driver::Native, Driver::Gnu, Driver::Ld, Driver::GnuPe].into_iter().enumerate() {
            for lookahead in ["value", "--", "--fatal-warnings"] {
                assert_eq!(operand_count(driver, word, Some(lookahead)), counts[i % counts.len()], "{driver:?} {word}");
            }
        }
    }
}

#[test]
fn every_gnu_pe_emulation_option_owns_its_declared_value() {
    for (rule, name) in rows(include_str!("../src/gnu-pe.txt")) {
        let count: usize = rule.parse().unwrap();
        for dash in ["-", "--"] {
            let flag = format!("{dash}{name}");
            assert_eq!(operand_count(Driver::GnuPe, &flag, Some("-m")), count, "{flag}");
            assert_eq!(operand_count(Driver::GnuPe, &format!("{flag}=7"), Some("-m")), 0);
        }
    }
}

#[test]
fn target_table_and_coff_handler_names_have_ownership_rules() {
    let target = include_str!("../../bald-args-targets/src/lib.rs");
    let declarations = target.split_once("target_options! {").unwrap().1.split_once('}').unwrap().0;
    let known: BTreeSet<_> = [
        include_str!("../src/elf.txt"),
        include_str!("../src/native.txt"),
        include_str!("data/extension-ownership.txt"),
    ]
    .into_iter()
    .flat_map(rows)
    .map(|(_, name)| name)
    .collect();
    for name in declarations.split('"').skip(1).step_by(2).filter(|s| s.starts_with("--")) {
        assert!(
            known.contains(name) || bald_args_spelling::known_gnu_long_option(name),
            "classify target option {name}"
        );
    }

    // The slash handlers split one word at ':'. They don't receive the raw
    // iterator and therefore cannot consume the following positional word.
    let catalog: BTreeSet<_> = rows(include_str!("../src/coff.txt"))
        .map(|(_, word)| word.trim_start_matches(['/', '-', '?']).trim_end_matches(':'))
        .collect();
    let mut extensions = BTreeSet::new();
    for source in [
        include_str!("../../bald-args-pe-options/src/lld.rs"),
        include_str!("../../bald-args-pe-options/src/pe.rs"),
        include_str!("../../bald-args-pe-mingw/src/lib.rs"),
    ] {
        for arm in source.lines().filter_map(|line| {
            line.strip_prefix("        ").filter(|rest| rest.starts_with('"') || rest.starts_with("| \""))
        }) {
            let pattern = arm.split("=>").next().unwrap().split(" if ").next().unwrap();
            for name in pattern.split('"').skip(1).step_by(2) {
                if !catalog.contains(name) {
                    extensions.insert(name);
                }
                for flag in [format!("/{name}"), format!("-{name}:value")] {
                    assert_eq!(operand_count(Driver::Coff, &flag, Some("-m")), 0, "{flag}");
                }
            }
        }
    }
    // lld::handle also delegates link.exe compatibility names to ignored().
    let compatibility = include_str!("../../bald-args-pe-compat/src/lib.rs");
    let body = compatibility.split_once("pub fn ignored(").unwrap().1.split_once("\n}").unwrap().0;
    for line in body.lines().map(str::trim) {
        let name = line.trim_start_matches("| ").strip_prefix('"').and_then(|s| s.strip_suffix('"')).or_else(|| {
            line.split_once("if name == \"").and_then(|(_, rest)| rest.split_once('"')).map(|(name, _)| name)
        });
        if let Some(name) = name
            && !catalog.contains(name)
        {
            extensions.insert(name);
        }
    }
    let reviewed: BTreeSet<_> = rows(include_str!("data/coff-option-effects.txt"))
        .flat_map(|(_, forms)| forms.split_whitespace())
        .filter_map(|form| form.strip_prefix("+/"))
        .map(|form| form.split_once(':').map_or(form, |(key, _)| key))
        .collect();
    assert_eq!(extensions, reviewed, "classify COFF handler extensions");
}

fn raw_parser_spellings() -> BTreeSet<String> {
    // Preserve the actual number of dashes, including PE and Darwin-only names.
    let crates = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let mut words = BTreeSet::new();
    let mut pending: Vec<_> = [
        "bald-args",
        "bald-args-parser",
        "bald-args-parse-a",
        "bald-args-parse-b",
        "bald-args-parse-c",
        "bald-args-parse-macho",
        "bald-args-parse-pe",
        "bald-args-pe-gnu",
        "bald-args-targets",
        "bald-args-lto",
        "bald-lld-lto-options",
    ]
    .into_iter()
    .map(|name| crates.join(name).join("src"))
    .collect();
    while let Some(path) = pending.pop() {
        if path.is_dir() {
            pending.extend(path.read_dir().unwrap().map(|entry| entry.unwrap().path()));
        } else if path.extension().is_some_and(|e| e == "rs") {
            let source = std::fs::read_to_string(path).unwrap();
            if source.starts_with("#![cfg(test)]") {
                continue;
            }
            for rest in source.split("\"-").skip(1) {
                let name = rest.strip_prefix('-').unwrap_or(rest);
                if !name.as_bytes().first().is_some_and(u8::is_ascii_alphabetic) {
                    continue;
                }
                let len = name.bytes().take_while(|c| c.is_ascii_alphanumeric() || b"-_".contains(c)).count();
                if matches!(name.as_bytes().get(len), Some(b'"' | b'=' | b':')) {
                    words.insert(format!("-{}", &rest[..rest.len() - name.len() + len]));
                }
            }
        }
    }
    words
}
