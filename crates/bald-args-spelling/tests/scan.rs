use bald_args_spelling::scan::gnu_operands;

#[test]
fn gnu_operand_counts_follow_long_only_and_optional_values() {
    for arg in ["-o", "--output", "-Map", "--Map", "-rpath", "--rpath", "--version-scr", "-T", "--version-script", "-P"]
    {
        assert_eq!(gnu_operands(arg), Some(1), "{arg}");
    }
    for arg in ["-oout", "--output=out", "-Map=out", "--rpath=lib", "--build-id", "--demangle", "-output", "-static"] {
        assert_eq!(gnu_operands(arg), Some(0), "{arg}");
    }
    assert_eq!(gnu_operands("input.o"), None);
    assert_eq!(gnu_operands("--rpa"), None, "GNU rejects an ambiguous abbreviation");
}

#[test]
fn every_exact_gnu_option_uses_the_count_from_its_row() {
    use bald_args_spelling::known_gnu_long_option;
    for row in include_str!("../src/gnu-options.txt").lines().filter(|s| !s.starts_with('#')) {
        let (name, identity) = row.split_once(' ').unwrap();
        let required = identity.contains("@required_argument:");
        let arg = format!("--{name}");
        assert!(known_gnu_long_option(&arg));
        assert!(known_gnu_long_option(&format!("---{name}=x=y")));
        assert_eq!(gnu_operands(&arg), Some(usize::from(required)), "{name}");
        assert_eq!(gnu_operands(&format!("{arg}=")), Some(0), "{name}");
        assert_eq!(gnu_operands(&format!("{arg}=é=x")), Some(0), "{name}");
    }
}

#[test]
fn expansions_and_short_clusters_do_not_steal_an_extra_operand() {
    use bald_args_spelling::{gnu_abbreviation, known_gnu_long_option};
    assert!(!known_gnu_long_option("--version-scr=x"));
    assert_eq!(gnu_abbreviation("--version-scr==é").unwrap().as_deref(), Some("--version-script==é"));
    assert_eq!(gnu_operands("--version-scr==é"), Some(0));
    assert_eq!(gnu_operands("--version-scr="), Some(0));
    assert_eq!(gnu_operands("-oé"), Some(0));
    assert_eq!(gnu_operands("-gvxV"), Some(0));
    assert_eq!(gnu_operands("-gvλ"), None);
    assert_eq!(gnu_operands("--gvxV"), None);
}
