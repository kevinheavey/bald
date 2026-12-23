use std::collections::BTreeSet;

/// Every option name that a command line for GNU ld may use.
pub fn gnu() -> BTreeSet<String> {
    // Include Bald's extra value-taking switches and LLD aliases accepted
    // by this parser, as well as GNU ld's own inventory.
    let mut spellings = BTreeSet::new();
    for line in include_str!("../../../bald-args-spelling/src/gnu-options.txt").lines().filter(|l| !l.starts_with('#'))
    {
        let (name, _) = line.split_once(' ').unwrap();
        for prefix in ["-", "--"] {
            spellings.insert(format!("{prefix}{name}"));
        }
    }
    for table in [
        include_str!("../../../bald-driver-options/src/native.txt"),
        include_str!("../../../bald-driver-options/src/elf.txt"),
    ] {
        for line in table.lines().filter(|l| !l.starts_with('#')) {
            let (_, name) = line.split_once(' ').unwrap();
            spellings.insert(name.to_owned());
        }
    }
    for line in
        include_str!("../../../bald-args-spelling/src/parsed-options.txt").lines().filter(|s| !s.starts_with('#'))
    {
        let (kind, name) = line.split_once(' ').unwrap();
        spellings.insert(format!("-{name}"));
        if kind == "long" {
            spellings.insert(format!("--{name}"));
        }
    }
    spellings
}
