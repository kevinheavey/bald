#![forbid(unsafe_code)]
use bald_validate_elf::{Elf, ReadError, Rela, Section, Symbol};
use bald_validate_placement::{Location, Locations};

fn section<'a>(name: &'a [u8], flags: u64, addr: u64, data: &'a [u8]) -> Section<'a> {
    Section {
        name,
        kind: 1,
        flags,
        addr,
        size: data.len() as u64,
        data,
        align: 1,
        entsize: 0,
        offset: 0,
        info: 0,
        link: 0,
    }
}

#[test]
fn a_copy_inside_a_released_slot_preserves_every_unowned_byte() {
    // The first LEA points at a 12-byte ordinary constant, moved to the
    // extension. The second points at a whole 4-byte string in the middle
    // of the released slot. The original pool still contains the string.
    let original = [0x48, 0x8d, 5, 0, 0, 0, 0].repeat(2);
    let primary = Section { align: 8, ..section(b".rodata.slot", 2, 0, b"abcdefghijkl") };
    let string = Section { entsize: 1, ..section(b".rodata.str1.1", 0x32, 0, b"new\0") };
    let func = Symbol { name: b"f", kind: 2, bind: 1, vis: 0, section: 1, value: 0, size: 14 };
    let slot = Symbol { name: b"", kind: 3, bind: 0, vis: 0, section: 2, value: 0, size: 0 };
    let null = Symbol { section: 0, kind: 0, ..slot };
    let empty = section(b"", 0, 0, &[]);
    let first = Rela { section: 1, offset: 3, kind: 2, symbol: 2, addend: -4 };
    let second = Rela { offset: 10, symbol: 3, ..first };
    let objects = [Elf {
        kind: 1,
        entry: 0,
        phoff: 0,
        segments: vec![],
        sections: vec![empty, section(b".text.f", 6, 0, &original), primary, string],
        symbols: vec![null, func, slot, Symbol { section: 3, kind: 0, name: b".Lnew", ..slot }],
        relas: vec![first, second],
    }];
    let moved = |bytes: &[u8], address: i32, primary_at: i32, extension: &[u8]| -> Result<(), ReadError> {
        let mut code = original.clone();
        code[3..7].copy_from_slice(&(primary_at - 0x1007).to_le_bytes());
        code[10..14].copy_from_slice(&(address - 0x100e).to_le_bytes());
        let image = Elf {
            kind: 3,
            entry: 0,
            phoff: 0,
            segments: vec![],
            relas: vec![],
            sections: vec![
                empty,
                section(b".text", 6, 0x1000, &code),
                section(b".bald.text", 6, 0x2000, &[]),
                section(b".rodata", 2, 0x3000, bytes),
                section(b".bald.rodata", 2, 0x4000, extension),
                section(b".bald.data", 3, 0x5000, &[]),
            ],
            symbols: vec![null, Symbol { value: 0x1000, ..func }],
        };
        let mut locations = Locations::from([
            ((0, 1), Location { address: 0x1000, output: 1 }),
            ((0, 2), Location { address: 0x3000, output: 3 }),
        ]);
        let dead = Default::default();
        let mut pool = bald_validate_merge::check(&objects, &image, &dead, 12, true).unwrap();
        assert_eq!(pool.resolve(0, &second), Some(0x300c));
        bald_validate_replacement::update(&objects, &image, &dead, &mut locations, &mut pool, &mut Default::default())?;
        assert_eq!(locations[&(0, 2)], Location { address: primary_at as u64, output: 4 });
        assert_eq!(pool.resolve(0, &second), Some(address as u64));
        Ok(())
    };
    let check = |bytes: &[u8], address: i32| moved(bytes, address, 0x4000, primary.data);
    let bytes = *b"abcdnew\0ijklnew\0";
    check(&bytes, 0x3004).unwrap();
    for at in 0..12 {
        let mut bad = bytes;
        bad[at] ^= 1;
        let expected =
            if (4..8).contains(&at) { "wrong copied merge bytes" } else { "unexplained retired read-only bytes" };
        assert!(matches!(check(&bad,0x3004),Err(ReadError::Malformed(s)) if s.contains(expected)));
    }
    // Even the correct bytes in the original pool are outside the slot.
    assert!(matches!(check(&bytes,0x300c),Err(ReadError::Malformed(s)) if s.contains("invalid read-only copy")));

    // Reversing the copies puts an 8-aligned constant after four
    // string bytes. Only the four bytes required for alignment are free.
    let old = b"abcdefghijklnew\0";
    let padded = *b"new\0\0\0\0\0abcdefghijkl";
    moved(old, 0x4000, 0x4008, &padded).unwrap();
    for at in 4..8 {
        let mut bad = padded;
        bad[at] = 1;
        assert!(
            matches!(moved(old,0x4000,0x4008,&bad),Err(ReadError::Malformed(s)) if s.contains("nonzero read-only extension padding"))
        );
    }
    let extra = [&padded[..8], &[0; 8], &padded[8..]].concat();
    assert!(moved(old, 0x4000, 0x4010, &extra).is_err());
}
