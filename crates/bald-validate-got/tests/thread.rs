#![forbid(unsafe_code)]

use bald_validate_elf::Rela;
use bald_validate_got::{Error, GOTTPOFF, Table};
use std::collections::BTreeMap;

#[test]
fn rebased_pointer_cannot_witness_a_fixed_thread_offset() {
    let r = Rela { section: 1, offset: 3, kind: GOTTPOFF, symbol: 1, addend: -4 };
    let original = [0x48, 0x8b, 0x05, 0, 0, 0, 0];
    let load_slot = [0x48, 0x8b, 0x05, 0xf9, 0x0f, 0, 0];
    let signed = [0x48, 0xc7, 0xc0, 0xf8, 0xff, 0xff, 0xff];
    let offset = (-8i64) as u64;
    let mut table = Table::client_with_locals(true, &BTreeMap::from([(0x2000, offset)]));
    assert!(matches!(table.check(&original, &load_slot, 0x1000, &r, offset), Err(Error::Contradiction(_))));
    let mut table = Table::client_with_locals(true, &BTreeMap::new());
    assert_eq!(table.check(&original, &signed, 0x1000, &r, offset).unwrap(), 0..7);
    assert!(table.check(&original, &signed, 0x1000, &Rela { kind: 42, ..r }, offset).is_err());
}

#[test]
fn initial_exec_add_preserves_both_registers_and_sign() {
    let r = Rela { section: 1, offset: 3, kind: GOTTPOFF, symbol: 1, addend: -4 };
    let mut table = Table::client_with_locals(true, &BTreeMap::new());
    let offset = (-32i64) as u64;
    for reg in 0u8..16 {
        let high = reg >> 3;
        let low = reg & 7;
        let input = [0x48 | high << 2, 0x03, 0x05 | low << 3, 0, 0, 0, 0];
        let lea = [0x48 | (high * 5), 0x8d, 0x80 | (low * 9), 0xe0, 0xff, 0xff, 0xff];
        let add = [0x48 | high, 0x81, 0xc0 | low, 0xe0, 0xff, 0xff, 0xff];
        let mut check = |bytes: &[u8]| table.check(&input, bytes, 0x1000, &r, offset);
        assert!(check(&add).is_ok());
        if low == 4 {
            assert!(check(&lea).is_err());
            continue;
        }
        assert_eq!(check(&lea).unwrap(), 0..7);
        for (byte, mask) in [(0, 1), (0, 4), (1, 2), (2, 1), (2, 8), (3, 1), (6, 128)] {
            let mut bad = lea;
            bad[byte] ^= mask;
            assert!(matches!(check(&bad), Err(Error::Contradiction(_))));
        }
    }
}
