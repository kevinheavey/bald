//! A transcoded image keeps a debug section's relocations in its input's
//! form (`bald_reloc_wire`), decoded when applied; the records must be the
//! ones widening them gives (`-r` output still widens them).
#![cfg(target_os = "linux")]

use bald_input_storage::LinkStorage;
use std::io::Write;

const DEBUG: usize = 300 << 10;
const RELOCATIONS: [(u64, i64); 3] = [(0, 16), (8, -4), (40, 7)];

/// An object with a large `.debug_info` and its relocation table.
fn object(class: u8, msb: bool, machine: u16, rel: bool) -> Vec<u8> {
    let wide = class == 2;
    let (ehdr, shdr, sym) = if wide { (64, 64, 24) } else { (52, 40, 16) };
    let word = if wide { 8 } else { 4 };
    let put = |d: &mut Vec<u8>, at: usize, width: usize, v: u64| {
        let bytes = if msb { v.to_be_bytes()[8 - width..].to_vec() } else { v.to_le_bytes()[..width].to_vec() };
        d[at..at + width].copy_from_slice(&bytes);
    };
    let mut d = vec![0u8; ehdr];
    d[..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', class, if msb { 2 } else { 1 }, 1]);
    put(&mut d, 16, 2, 1);
    put(&mut d, 18, 2, u64::from(machine));
    put(&mut d, 20, 4, 1);
    let text = d.len();
    d.extend([0u8; 16]);
    let debug = d.len();
    d.extend((0..DEBUG).map(|i| (i * 7 % 251) as u8));
    // REL keeps each addend in the word it relocates.
    for (offset, addend) in RELOCATIONS {
        let at = debug + offset as usize;
        put(&mut d, at, 4, addend as i32 as u32 as u64);
    }
    let entry = if wide {
        24
    } else if rel {
        8
    } else {
        12
    };
    let table = d.len().next_multiple_of(8);
    d.resize(table + RELOCATIONS.len() * entry, 0);
    for (n, (offset, addend)) in RELOCATIONS.into_iter().enumerate() {
        let at = table + n * entry;
        put(&mut d, at, word, offset);
        if wide {
            put(&mut d, at + 8, 8, (1 << 32) | 4);
            put(&mut d, at + 16, 8, addend as u64);
        } else {
            put(&mut d, at + 4, 4, (1 << 8) | 1);
            if !rel {
                put(&mut d, at + 8, 4, addend as i32 as u32 as u64);
            }
        }
    }
    let symtab = d.len().next_multiple_of(8);
    d.resize(symtab + 2 * sym, 0);
    // Symbol 1: .text's section symbol.
    if wide {
        d[symtab + sym + 4] = 3;
        put(&mut d, symtab + sym + 6, 2, 1);
    } else {
        d[symtab + sym + 12] = 3;
        put(&mut d, symtab + sym + 14, 2, 1);
    }
    let strtab = d.len();
    d.push(0);
    let names = d.len();
    let shstrtab: &[u8] = b"\0.text\0.debug_info\0.rela\0.symtab\0.strtab\0.shstrtab\0";
    d.extend_from_slice(shstrtab);
    let shoff = d.len().next_multiple_of(8);
    d.resize(shoff + 7 * shdr, 0);
    let header = |d: &mut Vec<u8>, i: usize, fields: [u64; 10]| {
        let widths = if wide { [4, 4, 8, 8, 8, 8, 4, 4, 8, 8] } else { [4; 10] };
        let mut at = shoff + i * shdr;
        for (value, width) in fields.into_iter().zip(widths) {
            put(d, at, width, value);
            at += width;
        }
    };
    let kind = if rel && !wide { 9 } else { 4 };
    header(&mut d, 1, [1, 1, 6, 0, text as u64, 16, 0, 0, 4, 0]);
    header(&mut d, 2, [7, 1, 0, 0, debug as u64, DEBUG as u64, 0, 0, 1, 0]);
    header(
        &mut d,
        3,
        [19, kind, 0x40, 0, table as u64, (RELOCATIONS.len() * entry) as u64, 4, 2, word as u64, entry as u64],
    );
    header(&mut d, 4, [25, 2, 0, 0, symtab as u64, 2 * sym as u64, 5, 2, word as u64, sym as u64]);
    header(&mut d, 5, [33, 3, 0, 0, strtab as u64, 1, 0, 0, 1, 0]);
    header(&mut d, 6, [41, 3, 0, 0, names as u64, shstrtab.len() as u64, 0, 0, 1, 0]);
    let (shoff_at, counts) = if wide { (40, 58) } else { (32, 46) };
    put(&mut d, shoff_at, word, shoff as u64);
    put(&mut d, counts, 2, shdr as u64);
    put(&mut d, counts + 2, 2, 7);
    put(&mut d, counts + 4, 2, 6);
    put(&mut d, if wide { 52 } else { 40 }, 2, ehdr as u64);
    d
}

fn mapped<'a>(storage: &'a LinkStorage, data: &[u8]) -> &'a [u8] {
    let mut file = tempfile::tempfile().unwrap();
    file.write_all(data).unwrap();
    // SAFETY: the test owns the temporary file and never changes it.
    let map = unsafe { memmap2::Mmap::map(&file) }.unwrap();
    bald_input_splice::note_shared_mapping(&map);
    storage.retain(map)
}

#[test]
fn input_form_tables_decode_to_the_widened_records() {
    for (name, class, msb, machine, rel) in
        [("i386.o", 1, false, 3u16, true), ("ppc32.o", 1, true, 20, false), ("s390x.o", 2, true, 22, false)]
    {
        let data = object(class, msb, machine, rel);
        let lazy = LinkStorage::new();
        let object =
            bald_test_support_par::par(|par| bald_input_parse::parse_object(par, &lazy, name, mapped(&lazy, &data)))
                .unwrap();
        assert_eq!(object.lazy_relas.len(), 1, "{name}: the debug table stays in its input form");
        let eager = LinkStorage::new();
        eager.set_relocatable_output(true);
        let widened =
            bald_test_support_par::par(|par| bald_input_parse::parse_object(par, &eager, name, mapped(&eager, &data)))
                .unwrap();
        assert!(widened.lazy_relas.is_empty(), "{name}: -r output widens every table");
        let rows = |relocations: bald_reloc_records::Relocations<'_>| {
            relocations.iter().map(|r| (r.r_offset, r.r_info, r.r_addend)).collect::<Vec<_>>()
        };
        let decoded = rows(object.relas_scratch(2).unwrap().view());
        assert_eq!(decoded, rows(*widened.relas_for(2).unwrap()), "{name}");
        assert_eq!(decoded.iter().map(|r| (r.0, r.2)).collect::<Vec<_>>(), RELOCATIONS, "{name}");
    }
}
