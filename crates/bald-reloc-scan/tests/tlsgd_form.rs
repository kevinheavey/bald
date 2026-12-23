use bald_reloc_scan::{GdForm, tlsgd_form};

const LARGE: [u8; 22] =
    [0x48, 0x8d, 0x3d, 0, 0, 0, 0, 0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x01, 0xd8, 0xff, 0xd0];
const SMALL: [u8; 16] = [0x66, 0x48, 0x8d, 0x3d, 0, 0, 0, 0, 0x66, 0x66, 0x48, 0xe8, 0, 0, 0, 0];

/// The last byte of an instruction such as `add $0x66000000, %eax` is no
/// prefix of the small model's `lea`.
#[test]
fn large_model_after_a_66_byte() {
    for before in [0x90, 0x66] {
        let code = [&[before][..], &LARGE].concat();
        assert!(matches!(tlsgd_form(&code, 4, false), Some(GdForm::Large)));
        assert!(tlsgd_form(&code, 4, true).is_none());
    }
}

#[test]
fn small_model_needs_its_prefix() {
    assert!(matches!(tlsgd_form(&SMALL, 4, false), Some(GdForm::Small)));
    assert!(tlsgd_form(&SMALL[1..], 3, false).is_none());
    assert!(matches!(tlsgd_form(&SMALL[1..], 3, true), Some(GdForm::Small)));
}
