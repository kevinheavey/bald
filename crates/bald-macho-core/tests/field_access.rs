use bald_macho_core::{read_field, write_field};
use bald_macho_types::{FieldWidth, RelocationInfo};

#[test]
fn relocation_fields_support_every_encoded_width() {
    assert_eq!(size_of::<FieldWidth>(), size_of::<usize>());
    let value = 0x0123_4567_89ab_cdefu64;
    for (length, width) in
        [FieldWidth::ONE, FieldWidth::TWO, FieldWidth::FOUR, FieldWidth::EIGHT].into_iter().enumerate()
    {
        let relocation = RelocationInfo { r_address: 1, r_info: 0xf9ff_ffff | (length as u32) << 25 };
        assert_eq!(relocation.width(), width);
        let size = 1 << length;
        assert_eq!(relocation.field_width(), size);
        assert_eq!(width.bytes(), size);
        let mut bytes = [0x55; 10];
        write_field(&mut bytes, 1, relocation.width(), value);
        let mut expected = [0x55; 10];
        expected[1..1 + size].copy_from_slice(&value.to_le_bytes()[..size]);
        assert_eq!(bytes, expected);
        let mask = u64::MAX >> (64 - 8 * size);
        assert_eq!(read_field(&bytes, 1, width), value & mask);
    }
}
