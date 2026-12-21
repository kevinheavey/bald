use bald_driver_options::{
    Driver,
    scan::{operand_count, pe_arity},
};

#[test]
fn pe_table_distinguishes_flags_operands_and_unknown_names() {
    assert_eq!(pe_arity("dynamicbase"), Some(0));
    assert_eq!(pe_arity("major-os-version"), Some(1));
    assert_eq!(pe_arity("major-os"), None);
    assert_eq!(pe_arity("major-os-version="), None);
    assert_eq!(pe_arity("Major-os-version"), None);
}

#[test]
fn only_gnu_pe_expands_a_unique_prefix_and_joined_values_are_complete() {
    fn count(driver: Driver, word: &str) -> usize {
        operand_count(driver, word, Some("--help"))
    }
    for dash in ["-", "--"] {
        let unique = format!("{dash}major-os");
        assert_eq!(count(Driver::GnuPe, &unique), 1);
        assert_eq!(count(Driver::Native, &unique), 0);
        assert_eq!(count(Driver::GnuPe, &format!("{dash}major-")), 0);
        assert_eq!(count(Driver::GnuPe, &format!("{dash}major-os=7")), 0);
        assert_eq!(count(Driver::Native, &format!("{dash}major-os-version")), 1);
    }
}

#[test]
fn pe_prefix_can_fall_back_to_a_gnu_name() {
    for (word, count) in [("--for", 1), ("--for=binary", 0), ("--out", 1), ("--no-om", 0), ("-for", 0)] {
        assert_eq!(operand_count(Driver::GnuPe, word, Some("-shared")), count, "{word}");
    }
}

#[test]
fn pe_prefix_width_agrees_with_rescanning_the_full_name() {
    use bald_args_spelling::gnu_abbreviation_iter;
    use bald_driver_options::scan::pe_long_options;
    for name in pe_long_options() {
        for n in 2..name.len() {
            for dash in ["-", "--"] {
                let word = format!("{dash}{}", &name[..n]);
                let Ok(Some(expanded)) = gnu_abbreviation_iter(&word, pe_long_options()) else { continue };
                let (key, count) = bald_args_spelling::scan::expanded_arity(&word, pe_long_options()).unwrap();
                assert_eq!(expanded, format!("--{key}"));
                for next in [None, Some("--help"), Some("42")] {
                    let rescanned = operand_count(Driver::GnuPe, &expanded, next);
                    assert_eq!(pe_arity(key).unwrap_or(count), rescanned, "{word} as {expanded}");
                }
            }
        }
    }
}
