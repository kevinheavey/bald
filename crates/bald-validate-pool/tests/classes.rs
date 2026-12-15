#![forbid(unsafe_code)]
use bald_validate_elf::Section;
use bald_validate_pool::Copies;

#[test]
fn mixed_classes_share_complete_bytes_only_when_the_alignment_fits() {
    // The first bytes below give one two-byte string in each successive
    // hash class. "c" is another in the first class, after byte 27.
    let strings = [
        27, 12, 5, 2, 44, 24, 8, 1, 7, 35, 69, 53, 47, 3, 6, 28, 21, 61, 13, 60, 10, 17, 164, 34, 9, 42, 114, 19, 4,
        11, 63, 14,
    ]
    .map(|b| [b, 0]);
    let mut copies = Copies::default();
    for (i, value) in strings.iter().enumerate() {
        copies.record_string(value, 1, (0, i), 0);
    }
    copies.record_string(b"c\0", 1, (1, 0), 0);
    copies.record_constant(b"c\0", 4, (1, 1), 0);
    copies.record_constant(b",\0", 2, (1, 2), 0);

    // A late byte-aligned constant still reuses the first copy, even
    // after another constant needed the second, four-aligned one.
    copies.record_constant(b"c\0", 1, (1, 3), 0);

    let mut data = strings.concat();
    data.splice(2..2, *b"c\0c\0");
    let out = Section {
        name: b".rodata",
        kind: 1,
        flags: 2,
        addr: 0x1000,
        offset: 0,
        size: data.len() as u64,
        align: 4,
        entsize: 0,
        link: 0,
        info: 0,
        data: &data,
    };
    copies.check(&out, 0).unwrap();
    let text = Section { flags: 0x32, align: 1, ..out };
    assert_eq!(copies.address(b"c\0", &text), Some(0x1002));
    assert_eq!(copies.address(b"c\0", &out), Some(0x1004));
    assert_eq!(copies.address(b",\0", &text), Some(0x100c));
    assert_eq!(copies.address(b",\0", &Section { align: 2, ..out }), Some(0x100c));
    assert_eq!(copies.address(b"c\0", &Section { align: 1, ..out }), Some(0x1002));
    let mut corrupt = data.clone();
    corrupt[12] ^= 1;
    assert!(copies.check(&Section { data: &corrupt, ..out }, 0).is_err());
}
