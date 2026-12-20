use bald_elf_replace_spans::cursor::Cursor;

#[test]
fn neither_alignment_nor_a_placement_can_wrap() {
    let mut cursor = Cursor::new(u64::MAX - 1, 0, 1).unwrap();
    assert!(cursor.take(2, 1).is_err());
    assert_eq!(cursor.next(), u64::MAX - 1);
    assert_eq!(cursor.take(1, 0), Ok(u64::MAX - 1));
    assert!(cursor.take(0, 2).is_err());
    assert_eq!(cursor.take(0, 3), Ok(u64::MAX));
}

#[test]
fn alignment_consumes_capacity_even_for_empty_sections() {
    let mut cursor = Cursor::new(2, 1, 10).unwrap();
    assert_eq!(cursor.take(0, 6), Ok(6));
    assert_eq!(cursor.take(4, 4), Ok(8));
    assert_eq!(cursor.take(1, 1).unwrap_err(), "a patch segment is full: 1 bytes asked at 0xc, where 0 are left");
    assert_eq!(cursor.next(), cursor.end());
    assert!(Cursor::new(0, 1, 0).is_err());
    assert!(Cursor::new(u64::MAX, 0, 1).is_err());
}

#[test]
fn placement_matches_widened_division_at_address_space_boundaries() {
    for next in [0, 1, 17, 1 << 63, u64::MAX - 15, u64::MAX - 1, u64::MAX] {
        for end in [next, next.saturating_add(16), u64::MAX] {
            for align in [0u64, 1, 3, 7, 16, 24, 1 << 63, u64::MAX - 1, u64::MAX] {
                let divisor = u128::from(align.max(1));
                let first = u128::from(next).div_ceil(divisor) * divisor;
                for size in [0, 1, 13, u64::MAX] {
                    let mut cursor = Cursor::new(next, 0, end - next).unwrap();
                    let after = first + u128::from(size);
                    let expected = (after <= u128::from(end)).then_some(first);
                    assert_eq!(cursor.take(size, align).ok().map(u128::from), expected);
                    assert_eq!(u128::from(cursor.next()), expected.map_or(u128::from(next), |_| after));
                }
            }
        }
    }
}

#[test]
fn template_uses_relro_and_leaves_the_last_whole_word_for_the_got() {
    let mut relro = Cursor::new(4, 0, 28).unwrap();
    let mut data = Cursor::new(16, 0, 72).unwrap();
    assert_eq!(Cursor::reserve_template(&mut relro, &mut data, 8, 2), Ok(24));
    assert_eq!((relro.next(), relro.end()), (4, 24));
    assert_eq!((data.next(), data.end()), (16, 88));
    assert!(relro.take(17, 8).is_err());
    assert_eq!(relro.take(16, 8), Ok(8));
    assert_eq!((relro.next(), relro.end()), (24, 24));
    // A full protected segment never spills into ordinary data.
    assert!(Cursor::reserve_template(&mut relro, &mut data, 0, 1).is_err());
    assert_eq!((relro.next(), relro.end()), (24, 24));
    assert_eq!((data.next(), data.end()), (16, 88));
}

#[test]
fn data_only_templates_round_down_and_reserve_even_an_empty_image() {
    let mut relro = Cursor::new(0, 0, 0).unwrap();
    let mut data = Cursor::new(0, 8, 9).unwrap();
    assert_eq!(Cursor::reserve_template(&mut relro, &mut data, 0, 0), Ok(8));
    assert!(data.take(1, 1).is_err());
    let mut data = Cursor::new(0, 1, 65).unwrap();
    assert_eq!(Cursor::reserve_template(&mut relro, &mut data, 3, 32), Ok(32));
    assert_eq!(data.take(24, 8), Ok(8));
    assert_eq!((relro.next(), relro.end()), (0, 0));
}
