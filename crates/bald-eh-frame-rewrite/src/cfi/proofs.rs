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
