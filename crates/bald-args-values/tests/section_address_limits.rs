#![cfg(kani)]

use bald_args_values::parse_section_address;

#[kani::proof]
#[kani::unwind(24)]
fn section_address_hex_limit() {
    let lld: bool = kani::any();
    let parse = |operand| parse_section_address(operand, lld).ok();
    assert_eq!(parse("ffffffffffffffff"), Some(u64::MAX));
    assert_eq!(parse("0ffffffffffffffff"), Some(u64::MAX));
    assert_eq!(parse("-ffffffffffffffff"), (!lld).then_some(1));

    let overflow = (!lld).then_some(u64::MAX);
    assert_eq!(parse("10000000000000000"), overflow);
    let negative_overflow = parse("-10000000000000000");
    assert_eq!(negative_overflow, overflow);
    assert!(parse("10000000000000000g").is_none());
    kani::cover!(negative_overflow == Some(u64::MAX), "GNU saturates a negative overflowing magnitude");
}
