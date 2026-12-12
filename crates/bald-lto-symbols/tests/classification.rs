use bald_input_types::{LtoUnit, RawInput};
use bald_lto_symbols::{InputKind, classify};
#[test]
fn opaque_dominates_mixed_in_both_orders() {
    let mixed = LtoUnit {
        grouped: false.into(),
        name: "a",
        archive_name_len: 0,
        archive_offset: None,
        rank: 0,
        read_until: 0,
        data: b"BC\xc0\xde",
        syms: Some(&[]),
        meta: &[],
        lazy: false,
        has_object_only: true,
    };
    let opaque = LtoUnit { syms: None, grouped: false.into(), has_object_only: false, ..mixed };
    assert_eq!(classify(&[]), InputKind::Ordinary);
    assert_eq!(classify(&[RawInput::Lto(&mixed)]), InputKind::Mixed);
    assert_eq!(classify(&[RawInput::Lto(&mixed), RawInput::Lto(&opaque)]), InputKind::Opaque);
    assert_eq!(classify(&[RawInput::Lto(&opaque), RawInput::Lto(&mixed)]), InputKind::Opaque);
}
