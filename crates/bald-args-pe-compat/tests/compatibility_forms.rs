use bald_args_pe_compat::ignored;

const NAMES: [&str; 11] = [
    "clrthreadattribute",
    "clrimagetype",
    "clrsupportlasterror",
    "clrunmanagedcodecheck",
    "noassembly",
    "assemblyresource",
    "assemblylinkresource",
    "assemblymodule",
    "keyfile",
    "keycontainer",
    "winmd",
];

#[test]
fn reviewed_forms_match_the_compatibility_handler() {
    use std::collections::BTreeSet;

    let reviewed: BTreeSet<_> = include_str!("../../bald-driver-options/tests/data/coff-option-effects.txt")
        .lines()
        .filter_map(|line| line.split_once(' '))
        .filter(|(family, _)| matches!(*family, "clr-compatibility" | "windows-metadata"))
        .flat_map(|(_, forms)| forms.split_whitespace())
        .map(str::to_owned)
        .collect();
    let mut accepted = BTreeSet::new();
    for name in NAMES {
        if ignored(name, None) {
            accepted.insert(format!("+/{name}"));
        }
        if ignored(name, Some("arbitrary")) {
            accepted.insert(format!("+/{name}:"));
        } else if ignored(name, Some("no")) {
            accepted.insert(format!("+/{name}:no"));
        }
    }
    assert_eq!(reviewed, accepted);
}
