use bald_layout_dyn_strings::base::validate_dynstr_growth;

#[test]
fn dynamic_string_capacity_is_fallible() {
    validate_dynstr_growth(1, [3, 5], "test").unwrap();
    assert!(validate_dynstr_growth(u32::MAX as usize, [0], "test").is_err());
    assert!(validate_dynstr_growth(usize::MAX, [0], "test").is_err());
}
