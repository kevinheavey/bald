//! Grouping DLLs by their first provider matches a global stable sort of
//! every import by provider key, byte for byte in each table.
use bald_pe_delay_import as delay;
use bald_pe_import::{Needed, order};

#[test]
fn grouping_matches_global_provider_order_for_spelling_ties_and_table_bytes() {
    for count in [63, 512] {
        let source: Vec<_> = (0..count)
            .map(|at| {
                let id = at * 37 % 128;
                let dll = ["A.dll", "B.dll", "C.dll"][id % 3];
                Needed {
                    dll: if at / 128 % 2 == 0 { dll.into() } else { dll.to_lowercase().into() },
                    symbol: format!("s{id}").into(),
                    name: format!("export{id}").into(),
                    hint: at as u16,
                    by_ordinal: id % 11 == 0,
                }
            })
            .collect();
        let key = |symbol: &[u8]| {
            let id: u16 = std::str::from_utf8(&symbol[1..]).unwrap().parse().unwrap();
            ((id / 32) as u8, (id % 3) as u8, id / 6)
        };
        let mut expected = source.clone();
        expected.sort_by_cached_key(|n| key(n.symbol.as_slice()));
        let mut actual = source;
        order::sort(&mut actual, key);
        let firsts = |rows: &[Needed]| {
            let mut seen = std::collections::HashSet::new();
            rows.iter()
                .filter(|n| seen.insert(n.dll.to_ascii_lowercase()))
                .map(|n| (n.dll.clone(), n.symbol.clone(), n.hint))
                .collect::<Vec<_>>()
        };
        assert_eq!(firsts(&actual), firsts(&expected));
        // GNU's plan groups each DLL's entries at its first, keeping their order.
        let grouped = |rows: &[Needed]| {
            let mut groups: Vec<(Vec<u8>, Vec<_>)> = Vec::new();
            for n in rows {
                let dll = n.dll.to_ascii_lowercase();
                let row = (n.dll.clone(), n.symbol.clone(), n.hint);
                match groups.iter_mut().find(|(name, _)| *name == dll) {
                    Some((_, rows)) => rows.push(row),
                    None => groups.push((dll, vec![row])),
                }
            }
            groups.into_iter().flat_map(|(_, rows)| rows).collect::<Vec<_>>()
        };
        assert_eq!(grouped(&actual), grouped(&expected));
        for selected in [None, Some(false), Some(true)] {
            let keep = |n: &&Needed| selected.is_none_or(|a| n.dll.as_slice().eq_ignore_ascii_case(b"a.dll") == a);
            let actual: Vec<_> = actual.iter().filter(keep).cloned().collect();
            let expected: Vec<_> = expected.iter().filter(keep).cloned().collect();
            for entry in [4, 8] {
                let a = bald_pe_import::plan(&actual, entry).unwrap();
                let b = bald_pe_import::plan(&expected, entry).unwrap();
                assert_eq!(bald_pe_import::write(&a, 0x1000).unwrap(), bald_pe_import::write(&b, 0x1000).unwrap());
                assert_eq!((a.iat_off, a.iat_slots), (b.iat_off, b.iat_slots));
                let a = bald_pe_import::plan_mixed(&actual, 80, 0x1000, 0x2000, entry, false).unwrap();
                let b = bald_pe_import::plan_mixed(&expected, 80, 0x1000, 0x2000, entry, false).unwrap();
                assert_eq!(bald_pe_import::write(&a, 0x1000).unwrap(), bald_pe_import::write(&b, 0x1000).unwrap());
            }
            for (arm64, i386) in [(false, false), (true, false), (false, true)] {
                let a = delay::plan_with_guard(&actual, arm64, i386, false).unwrap();
                let b = delay::plan_with_guard(&expected, arm64, i386, false).unwrap();
                let base = if i386 { 0x400000 } else { 0x140000000 };
                let a = delay::write(&a, (0x1000, 0x2000), 0x3000, 0x4000, base, 0x5000).unwrap();
                let b = delay::write(&b, (0x1000, 0x2000), 0x3000, 0x4000, base, 0x5000).unwrap();
                assert_eq!(
                    (a.data, a.writable, a.text, a.pdata, a.xdata, a.base_relocations),
                    (b.data, b.writable, b.text, b.pdata, b.xdata, b.base_relocations)
                );
            }
        }
    }
}
