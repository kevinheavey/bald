fn main() {
    for words in [
        &[][..],
        &[1],
        &[0],
        &[0x1020_3040, 7, 3, 0x10, 0b10101],
        &[0, (1u64 << 63) | 3, 1, 9],
        &[u64::MAX - 7],
        &[u64::MAX - 511, 1],
    ] {
        let raw: Vec<_> = words.iter().flat_map(|v| v.to_le_bytes()).collect();
        match decode(&raw) {
            Some(places) => println!("{places:?}"),
            None => println!("-"),
        }
    }
    assert!(decode(&[0; 7]).is_none());

    let (mut bytes, _) = fixture::empty(62);
    let base = 1u64 << 32;
    bytes[280..288].copy_from_slice(&16u64.to_le_bytes());
    bytes[512..520].copy_from_slice(&(base + 576).to_le_bytes());
    bytes[520..528].copy_from_slice(&3u64.to_le_bytes());
    bytes[576..584].copy_from_slice(&(-17i64).to_le_bytes());
    bytes[584..592].copy_from_slice(&1234i64.to_le_bytes());
    let image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let Ok(Some(t)) = table(&image) else {
        println!("missing table");
        return;
    };
    println!("{} {} {:?}", t.tags.address, t.tags.size, t.places);
    for r in relatives(&image, 8) {
        println!("{} {} {} {}", r.offset, r.sym, r.kind, r.addend as u64);
    }
    let rows = [
        Rela { offset: 12, sym: 0, kind: 8, addend: -7 },
        Rela { offset: 13, sym: 0, kind: 8, addend: 17 },
        Rela { offset: 14, sym: 3, kind: 8, addend: 23 },
        Rela { offset: 16, sym: 0, kind: 6, addend: 19 },
        Rela { offset: 20, sym: 0, kind: 8, addend: 99 },
        Rela { offset: 300, sym: 0, kind: 8, addend: 70 },
    ];
    for asked in [false, true] {
        println!("{}", without_table(asked, &rows, 8).is_some());
        println!("{}", without_table(asked, &rows[1..4], 8).is_some());
    }
    for (cap, bound) in [(64, 301), (8, 301), (64, 300)] {
        let table = Table { places: vec![0, 4, 12], tags: Tags { address: 32, size: 48 } };
        let mut writes = Writes::default();
        writes.put(9, vec![17]);
        let area = Area::new(4096, 256, 0, cap).unwrap();
        let made = table.rewrite(area, |x| (x < bound).then_some(x + 512), |x| x == 4, &rows, 8, &mut writes);
        if let Ok((other, _)) = made {
            print!("{:?}", other.iter().map(|r| r.offset).collect::<Vec<_>>());
        } else {
            print!("-");
        }
        for (at, data) in writes.bytes {
            print!(" {at} {data:?}");
        }
        println!();
    }
}
