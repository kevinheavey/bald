use bald_driver_options::{Driver, scan::Options};

fn check(option: &str, next: &str, takes: bool) {
    let args = [option, next, "last.o"];
    let mut words = Options::new(&args, Driver::Gnu);
    let (first, operands) = words.next().unwrap();
    assert_eq!(first, option);
    assert_eq!(operands, &args[1..1 + usize::from(takes)], "{args:?}");
    if takes {
        assert_eq!(words.next().unwrap().0, "last.o");
    } else if next == "--" {
        assert!(words.next().is_none());
    } else {
        assert_eq!(words.next().unwrap().0, next);
    }
}

#[test]
fn gnu_catalog_spellings_preserve_operand_boundaries() {
    let catalog = include_str!("../../bald-args-spelling/src/gnu-options.txt");
    for row in catalog.lines().filter(|s| !s.starts_with('#')) {
        let (name, rule) = row.split_once(' ').unwrap();
        let required = rule.contains("@required_argument:");
        for prefix in ["-", "--"] {
            // Binutils rewrites -lNAME to --library=NAME before long lookup.
            let long = prefix == "--" || (!rule.starts_with("two@") && !name.starts_with('l'));
            let takes = long && required;
            let spelling = format!("{prefix}{name}");
            for next in ["input.o", "--", "-Bstatic", "-Ldecoy"] {
                check(&spelling, next, takes);
                check(&format!("{spelling}=payload"), next, false);
            }
        }
    }
}

#[test]
fn optional_and_required_short_operands_preserve_option_looking_names() {
    for byte in b"aAbcefFhIlLmOoPRTuYyz" {
        let flag = format!("-{}", char::from(*byte));
        check(&flag, "--", true);
        check(&format!("{flag}joined"), "--", false);
    }
    for (word, g, threads) in [
        ("0", true, true),
        ("0xff", true, true),
        ("08", false, true),
        ("-Bstatic", false, false),
        ("+1", false, false),
        ("", false, false),
        ("--", false, false),
    ] {
        check("-G", word, g);
        check("--threads", word, threads);
    }
}

#[test]
fn unambiguous_gnu_long_prefixes_take_their_canonical_operands() {
    use std::collections::BTreeSet;
    let entries: Vec<_> = include_str!("../../bald-args-spelling/src/gnu-options.txt")
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| l.split_once(' ').unwrap())
        .collect();
    let reserved: BTreeSet<_> = include_str!("../../bald-args-spelling/src/parsed-options.txt")
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| l.split_once(' ').unwrap().1)
        .collect();
    for &(name, rule) in &entries {
        if matches!(name, "relax-gp" | "no-relax-gp") {
            continue;
        }
        for len in 2..name.len() {
            let prefix = &name[..len];
            if reserved.contains(prefix) || entries.iter().filter(|(s, _)| s.starts_with(prefix)).count() != 1 {
                continue;
            }
            for dash in ["--", "-"] {
                if dash == "-" && (prefix.starts_with('l') || rule.starts_with("two@")) {
                    continue;
                }
                let word = format!("{dash}{prefix}");
                check(&word, "--", rule.contains("@required_argument:"));
                check(&format!("{word}=arg"), "--", false);
            }
        }
    }
}
