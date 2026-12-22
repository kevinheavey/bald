use bald_validate_elf::Rela;
use bald_validate_x86::{Code, Error, Reference, check};

#[test]
fn validates_both_registers_and_the_flags_mode_of_an_evex_add() {
    let input = [0x62, 0x64, 0x84, 0x18, 0x01, 0x3d, 0, 0, 0, 0];
    let output = [0x62, 0xdc, 0x84, 0x18, 0x81, 0xc7, 0xf8, 0xff, 0xff, 0xff];
    let r = Rela { section: 1, offset: 6, kind: 50, symbol: 1, addend: -4 };
    let test = |bytes: &[u8]| check(&mut Code::new(&input), bytes, 0x400000, &r);
    let (range, reference) = test(&output).unwrap();
    assert_eq!(range, 0..10);
    assert!(matches!(reference, Reference::Immediate(n) if n == (-8i64) as u64));
    assert!(matches!(test(&input), Ok((_, Reference::Slot(_)))));
    for (i, value) in [(0, 0x61), (1, 0x7c), (1, 0xfc), (2, 0x94), (3, 0x10), (3, 0x1c), (4, 0x80), (5, 0xc6)] {
        let mut other = output;
        other[i] = value;
        assert!(matches!(test(&other), Err(Error::Contradiction(_))), "{other:x?}");
    }
}
