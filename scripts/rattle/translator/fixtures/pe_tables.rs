//! Names can contain any nonzero bytes. Compare the emitted files and all
//! name-dependent errors, including lookups using a different target key.
use bald_pe_export::{self as export, Entry};
use bald_pe_import::{self as import, Needed};

fn entry(name: &[u8], ordinal: u16) -> Entry {
    Entry { name: name.into(), target: None, ordinal, noname: false, forwarder: None }
}

fn exports() {
    let mut entries = vec![entry(b"\xfflocal", 5), entry(b"forward", 2), entry(b"_hidden", 7)];
    entries[0].target = Some(b"local".into());
    entries[1].forwarder = Some(b"OTHER.#15".into());
    entries[2].noname = true;
    for lld in [false, true] {
        let mut table =
            if lld { export::plan_lld(&entries, b"\xc3test.dll") } else { export::plan(&entries, b"\xc3test.dll") }
                .unwrap();
        let offsets: Vec<_> = (0..10).map(|i| table.cell_offset(i)).collect();
        println!("export {lld} {} {:?}", table.size, offsets);
        let mut addresses = Default::default();
        println!("missing {}", export::write(&table, 0, &addresses).unwrap_err());
        addresses.insert(b"local".into(), 0x2345);
        addresses.insert(b"_hidden".into(), 0x6789);
        let bytes = export::write(&table, 0x1234, &addresses).unwrap();
        assert_eq!(bytes.len() as u64, table.size);
        println!("export bytes {bytes:?}");
        table.rekey(b"\xfflocal", b"\xfe_alias");
        println!("rekey {}", export::write(&table, 0, &addresses).unwrap_err());
        addresses.insert(b"\xfe_alias".into(), 0x2345);
        assert_eq!(export::write(&table, 0x1234, &addresses).unwrap(), bytes);
        addresses.insert(b"\xfe_alias".into(), u64::MAX);
        println!("value {}", export::write(&table, 0, &addresses).unwrap_err());
        println!("base {}", export::write(&table, u64::MAX, &addresses).unwrap_err());
    }
    let duplicate = [entry(b"same", 1), entry(b"same", 2)];
    println!("duplicate {}", export::plan(&duplicate, b"a").unwrap_err());
    let multiple = export::plan_with::<true>(&duplicate, b"a").unwrap();
    println!("multiple {}", multiple.size);
    let collision = [entry(b"a", 7), entry(b"b", 7)];
    println!("ordinal {}", export::plan(&collision, b"a").unwrap_err());
    for bad in [b"".as_slice(), b"\0", b"a\0z"] {
        println!("name {}", export::plan(&[entry(bad, 1)], b"a.dll").unwrap_err());
        println!("dll {}", export::plan(&[], bad).unwrap_err());
        let mut e = entry(b"ok", 1);
        e.forwarder = Some(bad.into());
        println!("forwarder {}", export::plan(&[e], b"b").unwrap_err());
    }
}

fn need(dll: &[u8], name: &[u8], symbol: &[u8], hint: u16, by_ordinal: bool) -> Needed {
    Needed { dll: dll.into(), symbol: symbol.into(), name: name.into(), hint, by_ordinal }
}

fn imports() {
    let entries = [
        need(b"Test.DLL", b"\xfename", b"symbol_z", 20, false),
        need(b"\xffOTHER.dll", b"m", b"m", 1, false),
        need(b"tEsT.dLl", b"", b"symbol_a", 65535, true),
        need(b"\xffother.DLL", b"\x80", b"\x80", 0, false),
        need(b"\xfeother.DLL", b"\\x", b"x", 16, false),
    ];
    for width in [4, 8] {
        for gnu in [false, true] {
            for end in 0..=entries.len() {
                let needed = &entries[..end];
                let mut table =
                    if gnu { import::plan_gnu(needed, width) } else { import::plan(needed, width) }.unwrap();
                assert_eq!(table.entry_width(), width);
                let mut groups = 0;
                for (name, imports) in table.dlls() {
                    let symbols: Vec<_> = imports.collect();
                    println!("group {name:?} {symbols:?}");
                    groups += 1;
                }
                assert_eq!(groups, [0, 1, 2, 2, 2, 3][end]);
                let segments: Vec<_> = table.descriptor_ranges().collect();
                let slots: Vec<_> = needed.iter().map(|i| table.slot_off[&i.symbol]).collect();
                println!("import {width} {gnu} {end} {:?} {:?}", segments, slots);
                table.align_tables(3);
                let data = import::write(&table, 0x2003).unwrap();
                assert_eq!(data.len() as u64, table.size);
                println!("image {data:?}");
                if end != 0 {
                    table.detach_iat();
                    table.detach_iat();
                    let (descriptors, iat) = import::write_detached(&table, 0x3003, 0x8000).unwrap();
                    assert_eq!(iat.len() as u64, table.iat_size);
                    println!("detached {descriptors:?} {iat:?}");
                }
            }
        }
    }
    for bad in [0, 1, 2, 3, 5, 16, u64::MAX] {
        println!("width {bad} {}", import::plan(&entries, bad).err().unwrap());
    }
}

fn main() {
    exports();
    imports();
}
