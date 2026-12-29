use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_import::{Needed, plan, write};

#[test]
fn merged_directory_keeps_ilt_iat_and_named_entries_consistent() {
    for dlls in 1..=2 {
        let needed: Vec<_> = (0..dlls)
            .map(|index| Needed {
                dll: format!("d{index}.dll").into(),
                symbol: format!("f{index}").into(),
                name: format!("f{index}").into(),
                hint: 0,
                by_ordinal: false,
            })
            .collect();
        for (base, width) in [(0x2000, 4), (0x2004, 4), (0x2000, 8), (0x2004, 8)] {
            let mut table = plan(&needed, width).unwrap();
            table.align_tables(base);
            let bytes = write(&table, base).unwrap();
            assert_eq!(bytes.len() as u64, table.size);
            for (index, import) in needed.iter().enumerate() {
                let descriptor = index * 20;
                let get32 = |offset| Le::get_at::<u32>(&bytes, offset) as u64;
                let ilt = get32(descriptor);
                let iat = get32(descriptor + 16);
                assert_eq!((ilt % width, iat % width), (0, 0));
                assert_eq!(table.iat_slots[import.symbol.as_slice()] + table.iat_off + base, iat);
                let lookup = (ilt - base) as usize;
                let hint_name = if width == 4 { get32(lookup) } else { Le::get_at::<u64>(&bytes, lookup) };
                assert!(bytes[(hint_name - base) as usize + 2..].starts_with(import.name.as_slice()));
            }
        }
    }
}

fn imports() -> Vec<Needed> {
    vec![
        Needed {
            dll: "kernel32.dll".to_string().into(),
            symbol: "__imp_ExitProcess".to_string().into(),
            name: "ExitProcess".to_string().into(),
            hint: 7,
            by_ordinal: false,
        },
        Needed {
            dll: "kernel32.dll".to_string().into(),
            symbol: "__imp_ordinal".to_string().into(),
            name: Default::default(),
            hint: 42,
            by_ordinal: true,
        },
    ]
}

#[test]
fn writes_named_and_ordinal_imports() {
    let plan = plan(&imports(), 8).unwrap();
    let bytes = write(&plan, 0x1000).unwrap();
    assert_eq!(bytes.len(), usize::try_from(plan.size).unwrap());
    let get32 = |offset: usize| Le::get_at::<u32>(&bytes, offset) as usize;
    let (ilt, name, iat) = (get32(0) - 0x1000, get32(12) - 0x1000, get32(16) - 0x1000);
    assert_eq!(iat as u64, plan.iat_off);
    assert!(bytes[name..].starts_with(b"kernel32.dll\0"));
    let entries: Vec<u64> = (0..2).map(|index| Le::get_at::<u64>(&bytes, ilt + index * 8)).collect();
    assert!(entries.iter().any(|entry| entry >> 63 == 0));
    assert!(entries.contains(&((1 << 63) | 42)));
}

#[test]
fn tables_after_an_odd_descriptor_count_are_naturally_aligned() {
    let mut needed = imports();
    needed[1] = Needed {
        dll: "user32.dll".to_string().into(),
        symbol: "__imp_MessageBeep".to_string().into(),
        name: "MessageBeep".to_string().into(),
        hint: 0,
        by_ordinal: false,
    };
    let plan = plan(&needed, 8).unwrap();
    assert_eq!(plan.dir_size, 60);
    let bytes = write(&plan, 0).unwrap();
    for descriptor in 0..2 {
        let (ilt, iat) = (Le::get_at::<u32>(&bytes, descriptor * 20), Le::get_at::<u32>(&bytes, descriptor * 20 + 16));
        assert_eq!((ilt % 8, iat % 8), (0, 0));
    }
}

/// ARM64EC: the address tables detached, the table closes up behind them
/// and the descriptors and slots name the block written apart.
#[test]
fn detached_address_tables_are_written_apart() {
    let mut plan = plan(&imports(), 8).unwrap();
    let (size, iat_size) = (plan.size, plan.iat_size);
    plan.detach_iat();
    assert_eq!((plan.size, plan.iat_off), (size - iat_size, 0));
    let (table, iat) = bald_pe_import::write_detached(&plan, 0x4000, 0x3000).unwrap();
    assert_eq!((table.len() as u64, iat.len() as u64), (plan.size, iat_size));
    let ilt = Le::get_at::<u32>(&table, 0) as usize - 0x4000;
    assert_eq!(Le::get_at::<u32>(&table, 16), 0x3000);
    assert_eq!(&iat[..16], &table[ilt..ilt + 16]);
    assert!(plan.iat_slots.values().all(|&slot| slot < iat_size));
}
