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

#[test]
fn a_later_local_dynamic_base_can_jump_back_to_one_shared_displacement() {
    use bald_validate_elf::{Elf, Section, Symbol};
    use bald_validate_got::{fields, tls};
    // Both branches load the module base before the same MOV. The second
    // path reaches the MOV by a backward jump.
    let base = [0x48, 0x8d, 0x3d, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0];
    let relaxed = [0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 4, 0x25, 0, 0, 0, 0];
    let build = |pair: &[u8], disp| [pair, &[0x8b, 0x80, disp, 0, 0, 0, 0xc3], pair, &[0xeb, 0xeb]].concat();
    let input = build(&base, 0);
    let output = build(&relaxed, 8);
    let text = Section {
        name: b".text",
        kind: 1,
        flags: 6,
        addr: 0,
        offset: 0,
        size: input.len() as u64,
        align: 1,
        entsize: 0,
        link: 0,
        info: 0,
        data: &input,
    };
    let null = Symbol { name: b"", kind: 0, bind: 0, vis: 0, section: 0, value: 0, size: 0 };
    let value = Symbol { bind: 1, vis: 2, kind: 6, name: b"value", ..null };
    let helper = Symbol { bind: 1, name: b"__tls_get_addr", ..null };
    let reloc = |kind, offset| Rela {
        section: 1,
        kind,
        offset,
        symbol: if kind == 4 { 2 } else { 1 },
        addend: if kind == 21 { 0 } else { -4 },
    };
    let mut obj = Elf {
        kind: 1,
        entry: 0,
        phoff: 0,
        sections: vec![Section { flags: 0, ..text }, text],
        segments: vec![],
        symbols: vec![null, value, helper],
        relas: vec![reloc(20, 3), reloc(4, 8), reloc(21, 14), reloc(20, 22), reloc(4, 27)],
    };
    assert_eq!(tls::resolver(&obj), Ok(Some(2)));
    let check = |bytes: &[u8]| {
        fields::check::<Error>(&input, bytes, 0, &obj.relas, &mut Table::default(), |r| {
            Ok(if r.kind == 21 { 8 } else { 0 })
        })
    };
    assert_eq!(check(&output), Ok(5));
    for at in [0, 14, 19, 32] {
        let mut bad = output.clone();
        bad[at] ^= 1;
        assert!(matches!(check(&bad), Err(Error::Contradiction(_))));
    }
    obj.relas.remove(2);
    assert_eq!(tls::resolver(&obj), Err("missing DTPOFF32 reference after TLSLD"));
    obj.relas[2..].copy_from_slice(&[reloc(20, 8), reloc(4, 13)]);
    assert_eq!(tls::resolver(&obj), Err("overlapping TLSLD bases"));
}
