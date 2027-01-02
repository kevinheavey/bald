use super::{Indexed, LocalChunk, Row, Selection, collect::Records};
use bald_elf_abi::Sym;
use bald_elf_types::{SHN_ABS, STT_FILE, STT_TLS};
use bald_input_storage::LinkStorage;
use bald_input_types::SymbolValue;

fn symbol(name: u32, kind: u8, section: u16) -> Sym {
    Sym { st_name: name, st_info: kind, st_other: 0xff, st_shndx: section, st_value: 0xee, st_size: 1 << 35 }
}

#[test]
fn names_and_values_come_from_the_selected_indices() {
    let source = [symbol(0, 0, 0), symbol(1, STT_TLS, 2), symbol(7, STT_TLS, SHN_ABS)];
    let values = [SymbolValue::ZERO, SymbolValue::resolved(0x1028), SymbolValue::resolved(0x47)];
    let rows = [Row { index: 2, section: SHN_ABS, name_len: 3 }, Row { index: 1, section: 4, name_len: 5 }];
    let indexed = Indexed {
        symbols: &source,
        strtab: b"\0local\0abs\0",
        values: &values,
        rows: &rows,
        tls: 0x1000,
        other_mask: 3,
        gnu_unique: false,
        name_bytes: 10,
    };
    let chunk = LocalChunk::Indexed(&indexed);
    let list: Vec<_> = chunk.records().collect();
    let full = LocalChunk::Full(&list);
    assert_eq!(chunk.len(), 2);
    assert_eq!(chunk.name_bytes(), full.name_bytes());
    assert_eq!(chunk.name(0), Some(&b"abs"[..]));
    assert_eq!(chunk.name(1), Some(&b"local"[..]));
    assert_eq!(chunk.name(2), None);
    assert_eq!(chunk.first().map(|(s, _)| s.st_value), Some(0x47));
    let local = list[1].0;
    assert_eq!((local.st_shndx, local.st_value, local.st_other, local.st_size), (4, 40, 3, 1 << 35));
}

#[test]
fn long_names_use_the_original_string_including_after_growth() {
    let storage = LinkStorage::new();
    let mut selected = storage.with_arena(|arena| Selection::new(arena, 1));
    let mut strtab = vec![0];
    let mut symbols = Vec::new();
    let lengths = [1, 65534, 65535, 65536, 95003];
    for (i, len) in lengths.into_iter().enumerate() {
        symbols.push(symbol(strtab.len() as u32, STT_FILE, SHN_ABS));
        strtab.extend(std::iter::repeat_n(b'a' + i as u8, len));
        strtab.push(0);
        selected.push(&storage, i as u32, SHN_ABS, len, || lengths.len() - i);
    }
    assert_eq!(selected.written, lengths.len());
    assert_eq!(selected.bytes, strtab.len() - 1);
    // SAFETY: exactly one successful push above per element in this prefix.
    let rows = unsafe { selected.rows[..selected.written].assume_init_ref() };
    let indexed = Indexed {
        symbols: &symbols,
        strtab: &strtab,
        values: &[SymbolValue::ZERO; 5],
        rows,
        name_bytes: selected.bytes,
        tls: 0,
        other_mask: 0xff,
        gnu_unique: true,
    };
    let chunk = LocalChunk::Indexed(&indexed);
    for (i, (_, name)) in indexed.records().enumerate() {
        assert_eq!(name.len(), lengths[i]);
        assert_eq!(chunk.name(i), Some(name));
        assert!(name.iter().all(|&b| b == b'a' + i as u8));
    }
}

#[test]
fn materialized_locals_keep_origins_and_prefix_with_file_zero() {
    let storage = LinkStorage::new();
    let mut records = storage.with_arena(|a| Records::new(a, 1, true));
    records.push(&storage, 3, (symbol(0, 1, 1), b"first"), || unreachable!());
    records.push(&storage, 17, (symbol(0, 1, 1), b"next"), || 1);
    let (chunk, indices) = records.finish(&storage, || Some((symbol(0, STT_FILE, SHN_ABS), b"file")));
    assert_eq!(indices, &[0, 3, 17]);
    assert_eq!(chunk.name_bytes(), 16);
    assert_eq!(chunk.records().map(|(_, n)| n).collect::<Vec<_>>(), [&b"file"[..], &b"first"[..], &b"next"[..]]);
}
