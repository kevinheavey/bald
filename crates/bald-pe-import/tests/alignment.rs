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
                assert_eq!(table.slot_off[import.symbol.as_slice()] + base, iat);
                let lookup = (ilt - base) as usize;
                let hint_name = if width == 4 { get32(lookup) } else { Le::get_at::<u64>(&bytes, lookup) };
                assert!(bytes[(hint_name - base) as usize + 2..].starts_with(import.name.as_slice()));
            }
        }
    }
}
