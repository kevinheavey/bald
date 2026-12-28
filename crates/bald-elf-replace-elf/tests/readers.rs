use bald_elf_replace_elf::{Symbol, span, u16_at, u32_at, u64_at};

#[test]
fn a_symbol_has_each_field_at_its_wire_offset() {
    let symbol = Symbol {
        name: 0x0403_0201,
        info: 5,
        other: 6,
        shndx: 0x0807,
        value: 0x100f_0e0d_0c0b_0a09,
        size: 0x1817_1615_1413_1211,
    };
    let bytes = symbol.encode();
    assert_eq!(bytes, std::array::from_fn(|i| i as u8 + 1));
    assert_eq!(Symbol::read(&bytes, 0), Some(symbol));
}

#[test]
fn field_and_span_bounds() {
    let data = [0xff, 1, 2, 3, 4, 5, 6, 7, 8];
    assert_eq!(u16_at(&data, 7), Some(0x0807));
    assert_eq!(u32_at(&data, 5), Some(0x0807_0605));
    assert_eq!(u64_at(&data, 1), Some(0x0807_0605_0403_0201));
    assert_eq!(u16_at(&data, 8), None);
    assert_eq!(u32_at(&data, 6), None);
    assert_eq!(u64_at(&data, 2), None);
    assert_eq!(u16_at(&data, usize::MAX), None);
    assert_eq!(u32_at(&data, usize::MAX), None);
    assert_eq!(u64_at(&data, usize::MAX), None);
    assert_eq!(span(&data, 1, 8), Some(&data[1..]));
    assert_eq!(span(&data, 9, 0), Some(&data[9..]));
    for (at, size) in [(1, 9), (10, 0), (1, u64::MAX), (u64::MAX, 1)] {
        assert_eq!(span(&data, at, size), None);
    }
}
