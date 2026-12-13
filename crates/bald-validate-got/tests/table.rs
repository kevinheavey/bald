#![forbid(unsafe_code)]
use bald_validate_elf::{Elf, Rela, Section, Symbol};
use bald_validate_got::{Error, Table};

fn image(data: &[u8]) -> Elf<'_> {
    let got = Section {
        name: b".got",
        kind: 1,
        flags: 3,
        addr: 0x2000,
        offset: 0,
        size: data.len() as u64,
        align: 8,
        entsize: 0,
        link: 0,
        info: 0,
        data,
    };
    let plt = Section { name: b".got.plt", addr: 0x8000, size: 24, data: &[0; 24], ..got };
    let anchor =
        Symbol { name: b"_GLOBAL_OFFSET_TABLE_", section: 1, bind: 0, kind: 0, vis: 2, value: plt.addr, size: 0 };
    Elf {
        kind: 2,
        entry: 0x1000,
        phoff: 64,
        sections: vec![got, plt],
        symbols: vec![anchor],
        segments: vec![],
        relas: vec![],
    }
}

fn indirect(table: &mut Table<'_>, address: u64, target: u64) -> Result<(), Error> {
    let r = Rela { kind: 9, offset: 3, addend: -4, symbol: 2, section: 1 };
    let input = [0x48, 0x8b, 0x05, 0, 0, 0, 0];
    let mut actual = input;
    actual[3..].copy_from_slice(&(address as i32 - 0x1007).to_le_bytes());
    table.check(&input, &actual, 0x1000, &r, target).map(|_| ())
}

#[test]
fn every_reference_must_reach_a_slot_holding_its_own_winner() {
    let data = [1u64.to_le_bytes(), 2u64.to_le_bytes()].concat();
    let mut table = Table::new(&image(&data), false).unwrap();
    // Repeated uses of the same slot are valid. A different well-aligned
    // slot holding a different, otherwise valid target is not.
    indirect(&mut table, 0x2008, 2).unwrap();
    indirect(&mut table, 0x2008, 2).unwrap();
    assert!(matches!(indirect(&mut table, 0x2008, 1), Err(Error::Contradiction(_))));
    for address in [0x1ff8, 0x2001, 0x2010, 0x8000] {
        assert!(matches!(indirect(&mut table, address, 2), Err(Error::Contradiction(_))));
    }
    indirect(&mut table, 0x2000, 1).unwrap();
    table.finish().unwrap();
}

#[test]
fn unreferenced_slots_and_dirty_reserves_are_rejected() {
    for (length, dirty, incremental, ok) in [
        (16, false, false, false),
        (8, false, false, true),
        (0x4010, false, true, true),
        (0x4010, true, true, false),
        (0x4020, false, true, false),
    ] {
        let mut data = vec![0; length];
        data[0] = 7;
        if dirty {
            data[length - 1] = 8;
        }
        let mut table = Table::new(&image(&data), incremental).unwrap();
        indirect(&mut table, 0x2000, 7).unwrap();
        assert_eq!(table.finish().is_ok(), ok);
    }
}

#[test]
fn hidden_anchor_and_zero_header_are_part_of_the_claim() {
    let mut elf = image(&[0; 8]);
    assert!(matches!(Table::new(&elf, false).unwrap().finish(), Err(Error::Contradiction(_))));
    elf.symbols[0].value += 8;
    assert!(matches!(Table::new(&elf, false), Err(Error::Contradiction(_))));
    elf.symbols[0].value -= 8;
    elf.sections[1].data = &[1; 24];
    assert!(matches!(Table::new(&elf, false), Err(Error::Contradiction(_))));
}

#[test]
fn incremental_relro_spare_is_separately_rounded_and_zeroed() {
    for (bytes, extra) in [(3, 0), (4, 16), (40, 16), (67, 16), (68, 32), (256, 64)] {
        let relro = vec![0; bytes];
        let capacity = 0x4010 + extra;
        for (size, dirty) in [(capacity - 16, false), (capacity, false), (capacity, true), (capacity + 16, false)] {
            let mut data = vec![0; size];
            data[0] = 7;
            data[size - 1] = u8::from(dirty);
            let mut elf = image(&data);
            elf.sections.push(Section {
                name: b".data.rel.ro",
                addr: 0x1800,
                data: &relro,
                size: bytes as u64,
                ..elf.sections[0]
            });
            let mut table = Table::new(&elf, true).unwrap();
            indirect(&mut table, 0x2000, 7).unwrap();
            assert_eq!(table.finish().is_ok(), size == capacity && !dirty);
        }
    }
}

#[test]
fn local_client_slots_must_be_used_and_bias_safe() {
    let words = std::collections::BTreeMap::from([(0x2008, 0x3000)]);
    let client = || Table::client_with_locals(true, &words);
    assert!(client().finish().is_err());
    assert!(indirect(&mut client(), 0x2000, 0x3000).is_err());
    let mut table = client();
    indirect(&mut table, 0x2008, 0x3000).unwrap();
    indirect(&mut table, 0x2008, 0x3000).unwrap();
    table.finish().unwrap();

    let r = Rela { kind: 42, offset: 3, addend: -4, symbol: 2, section: 1 };
    let original = [0x48, 0x8b, 0x05, 0, 0, 0, 0];
    let immediate = [0x48, 0xc7, 0xc0, 0, 0x30, 0, 0];
    let mut fixed = Table::client_with_locals(false, &words);
    fixed.check(&original, &immediate, 0x1000, &r, 0x3000).unwrap();
    assert!(client().check(&original, &immediate, 0x1000, &r, 0x3000).is_err());
}
