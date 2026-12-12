fn operands(expression: bool) {
    let width = if kani::any() { 4 } else { 8 };
    let mut bytes: [u8; 13] = kani::any();
    let end = if expression {
        bytes[0] = 0x0f;
        bytes[1] = 2;
        bytes[2] = 1;
        4
    } else {
        bytes[0] = 0x0e;
        bytes[1] |= 128;
        bytes[2] &= 127;
        3
    };
    bytes[end] = 1;
    let n = usize::from(kani::any::<u8>() % 14).min(end + 1 + width);
    let mut field = None;
    let ok = super::walk(&bytes[..n], 0, width, |at| {
        assert!(field.replace(at).is_none());
    })
    .is_ok();
    assert_eq!(ok, n == 0 || n == end || n == end + 1 + width);
    if ok {
        assert_eq!(field, (n > end).then_some(end + 1));
    }
    kani::cover!(ok && field.is_some(), "set_loc after operand");
    kani::cover!(!ok && n == end + width, "short address");
}
#[kani::proof]
#[kani::unwind(3)]
fn skip_expression() {
    operands(true);
}
#[kani::proof]
#[kani::unwind(3)]
fn skip_leb() {
    operands(false);
}

// Compose a two-byte ULEB instruction and an expression containing
// an embedded set_loc opcode. Observe the walker's callback directly.
// The public collector discards those fields on error (tests/mixed_cfi.rs).
#[kani::proof]
#[kani::unwind(4)]
fn mixed_operands_preserve_set_location_offsets() {
    let mut bytes: [u8; 19] = kani::any();
    let width: usize = if kani::any() { 4 } else { 8 };
    let reverse: bool = kani::any();
    let (expression, leb) = if reverse { (4, 1) } else { (1, 7) };
    bytes[expression] = 0x10;
    bytes[expression + 1] |= 128;
    bytes[expression + 2] &= 127;
    bytes[expression + 3] = 2;
    bytes[expression + 4] = 1;
    bytes[leb] = 0x0e;
    bytes[leb + 1] |= 128;
    bytes[leb + 2] &= 127;
    bytes[10] = 1;
    let n = kani::any_where(|n: &usize| (1..=11 + width).contains(n));
    let mut field = None;
    let result = super::walk(&bytes[..n], 1, width, |at| {
        assert!(field.replace(at).is_none());
    });
    // Independent boundaries from the wire operand lengths. The final
    // location follows the two instruction widths in either permutation.
    let first_end = 1 + if reverse { 3 } else { 6 };
    let complete = n == 11 + width;
    let valid = n == 1 || n == first_end || n == 10 || complete;
    assert!(result.is_ok() == valid);
    // set_loc is emitted on seeing its opcode, even when its
    // following address proves truncated and the walk returns an error.
    assert!(field == (n >= 11).then_some(11));
    if !valid {
        let short_body = (expression + 4..expression + 6).contains(&n) || n >= 11;
        assert!(matches!(result, Err(super::Failure::Invalid(_))) == short_body);
        assert!(matches!(result, Err(super::Failure::Missing(_))) != short_body);
    }
    kani::cover!(reverse && complete && width == 4, "expression before four-byte address");
    kani::cover!(!reverse && complete && width == 8, "LEB before eight-byte address");
    kani::cover!(n == expression + 5, "truncated expression body");
    kani::cover!(n == leb + 2, "truncated continuation");
    kani::cover!(n == 10 + width, "truncated address");
}
