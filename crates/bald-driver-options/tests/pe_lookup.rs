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
