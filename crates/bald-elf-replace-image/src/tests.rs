use super::{Image, Tls};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_replace_elf::{SECTION_SIZE, STV_HIDDEN, SYMBOL_SIZE, Section, Symbol};
use bald_elf_types::{SHN_XINDEX, SHT_STRTAB, SHT_SYMTAB, SHT_SYMTAB_SHNDX, STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_TLS};
use rustc_hash::FxHashSet;

fn fixture(entries: &[(&str, u8, u8, u32, u64)], extended: Option<&[u32]>) -> Vec<u8> {
    let mut strings = vec![0];
    let mut symbols = vec![0; SYMBOL_SIZE];
    for &(name, info, other, shndx, value) in entries {
        symbols.extend(Symbol { name: strings.len() as u32, info, other, shndx, value, size: 1 }.encode());
        strings.extend(name.bytes());
        strings.push(0);
    }
    let count = 3 + usize::from(extended.is_some());
    let mut bytes = vec![0; 64 + count * SECTION_SIZE];
    bytes[..6].copy_from_slice(b"\x7fELF\x02\x01");
    Le::put_at(&mut bytes, 16, 2u16);
    Le::put_at(&mut bytes, 40, 64u64);
    Le::put_at(&mut bytes, 60, count as u16);
    Le::put_at(&mut bytes, 62, 1u16);
    for (index, kind, payload, link) in [
        (1, SHT_STRTAB, strings, 0),
        (2, SHT_SYMTAB, symbols, 1),
        (3, SHT_SYMTAB_SHNDX, extended.unwrap_or_default().iter().flat_map(|v| v.to_le_bytes()).collect(), 2),
    ]
    .into_iter()
    .take(count - 1)
    {
        let section =
            Section { kind, offset: bytes.len() as u64, size: payload.len() as u64, link, ..Section::default() };
        let at = 64 + index * SECTION_SIZE;
        bytes[at..at + SECTION_SIZE].copy_from_slice(&section.encode());
        bytes.extend(payload);
    }
    bytes
}

fn names() -> FxHashSet<&'static [u8]> {
    [
        b"global".as_slice(),
        b"local",
        b"hidden",
        b"duplicate",
        b"tls",
        b"tls-duplicate",
        b"undefined",
        b"extended",
        b"glob",
    ]
    .into_iter()
    .collect()
}

#[test]
fn repeated_queries_keep_hidden_duplicate_tls_and_extended_symbols() {
    let bytes = fixture(
        &[
            ("global", STB_GLOBAL << 4, 0, 1, 17),
            ("local", STB_LOCAL << 4, 0, 1, 18),
            ("hidden", STB_LOCAL << 4, STV_HIDDEN, 1, 19),
            ("duplicate", STB_WEAK << 4, 0, 1, 20),
            ("duplicate", STB_WEAK << 4, 0, 1, 21),
            ("tls", STB_GLOBAL << 4 | STT_TLS, 0, 1, 7),
            ("tls-duplicate", STB_GLOBAL << 4 | STT_TLS, 0, 1, 8),
            ("tls-duplicate", STB_GLOBAL << 4 | STT_TLS, 0, 1, 9),
            ("undefined", STB_GLOBAL << 4, 0, 0, 0),
            ("extended", STB_GLOBAL << 4, 0, u32::from(SHN_XINDEX), 29),
        ],
        Some(&[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70_001]),
    );
    let mut image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    image.parsed.tls = Some(Tls { start: 0x1000, initialized: 0x1008, end: 0x1010, align: 8 });
    let names = names();
    let globals = bald_test_support_par::par(|par| image.globals(par, &names));
    for name in [b"local".as_slice(), b"undefined", b"glob"] {
        assert!(!globals.contains_key(name));
    }
    assert_eq!(globals[b"global".as_slice()].unwrap().value, 17);
    assert_eq!(globals[b"hidden".as_slice()].unwrap().value, 19);
    assert_eq!(globals[b"duplicate".as_slice()], None);
    assert_eq!(globals[b"tls-duplicate".as_slice()], None);
    assert_eq!(globals[b"tls".as_slice()].unwrap().value, 0x1007);
    assert_eq!(globals[b"extended".as_slice()].unwrap().shndx, 70_001);
    let decoded = bald_test_support_par::par(|par| image.symbols(par)).unwrap();
    assert_eq!(decoded, bald_test_support_par::par(|par| image.elf.symbols(par, image.symtab.unwrap())).unwrap());
    assert_eq!(
        bald_test_support_par::par(|par| image.thread_locals(par, &names)),
        [(b"tls".to_vec(), 0x1007)].into_iter().collect()
    );
    assert_eq!(bald_test_support_par::par(|par| image.globals(par, &names)), globals);
    assert_eq!(decoded.as_ptr(), bald_test_support_par::par(|par| image.symbols(par)).unwrap().as_ptr());
}

#[test]
fn empty_queries_do_not_decode_the_output_symbols() {
    let bytes = fixture(&[("global", STB_GLOBAL << 4, 0, 1, 17)], None);
    let image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let empty = FxHashSet::default();
    assert!(bald_test_support_par::par(|par| image.globals(par, &empty)).is_empty());
    assert!(bald_test_support_par::par(|par| image.thread_locals(par, &empty)).is_empty());
    assert!(bald_test_support_par::par(|par| image.imports(par, &empty)).is_empty());
    assert!(bald_test_support_par::par(|par| image.exports(par, &empty)).is_empty());
    assert!(image.symbols.get().is_none());
}

#[test]
fn malformed_extended_indices_never_expose_partial_query_results() {
    let entries =
        [("tls", STB_GLOBAL << 4 | STT_TLS, 0, 1, 7), ("global", STB_GLOBAL << 4, 0, u32::from(SHN_XINDEX), 17)];
    for extended in [None, Some([0u32].as_slice())] {
        let bytes = fixture(&entries, extended);
        let mut image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        image.parsed.tls = Some(Tls { start: 0x1000, initialized: 0x1008, end: 0x1010, align: 8 });
        assert!(bald_test_support_par::par(|par| image.globals(par, &names())).is_empty());
        assert!(bald_test_support_par::par(|par| image.thread_locals(par, &names())).is_empty());
        assert_eq!(image.symbols.get(), Some(&None));
    }
}

#[test]
fn each_output_image_decodes_its_own_symbol_values() {
    for value in [17, 91] {
        let bytes = fixture(&[("global", STB_GLOBAL << 4, 0, 1, value)], None);
        let image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        assert_eq!(
            bald_test_support_par::par(|par| image.globals(par, &names()))[b"global".as_slice()].unwrap().value,
            value
        );
    }
}

#[test]
fn more_definitions_than_tags_are_still_queried_by_exact_name() {
    // All share a prefix and length, and at least two must share a tag.
    let names: Vec<_> = (0..65_537).map(|i| format!("definition_{i:05}")).collect();
    let entries: Vec<_> =
        names.iter().enumerate().map(|(i, name)| (name.as_str(), STB_GLOBAL << 4, 0, 1, i as u64)).collect();
    let bytes = fixture(&entries, None);
    let image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    bald_test_support_par::install(&pool, |par| {
        // Ask in batches and again in a single query of the cached results.
        for batch in names.chunks(8192).chain(std::iter::once(names.as_slice())) {
            let mut query: FxHashSet<_> = batch.iter().map(|name| name.as_bytes()).collect();
            query.insert(b"definition_99999");
            query.insert(b"definition_00000\0tail");
            let found = image.globals(par, &query);
            assert_eq!(found.len(), batch.len());
            for name in batch {
                let value = name.strip_prefix("definition_").unwrap().parse::<u64>().unwrap();
                assert_eq!(found[name.as_bytes()].unwrap().value, value);
            }
        }
    });
}

#[test]
fn dynamic_queries_keep_exact_names_and_first_surviving_slots() {
    let entry = |name| (name, STB_GLOBAL << 4, 0, 1, 0);
    for size in [4, 65_537] {
        let mut entries = vec![entry("ending"); size];
        entries[0] = entry("longest");
        entries[1] = ("end", STB_GLOBAL << 4, 0, 0, 0);
        entries[2] = entry("ok");
        let mut bytes = fixture(&entries, None);
        Le::put_at(&mut bytes, 64 + 2 * SECTION_SIZE + 4, bald_elf_types::SHT_DYNSYM);
        let image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let wanted = [b"end".as_slice(), b"longest", b"ok"].into_iter().collect();
        let rela = |sym, offset| bald_elf_replace_elf::Rela { sym, offset, kind: 1, addend: 0 };
        let relas = [rela(1, 7), rela(3, 8), rela(2, 9), rela(3, 10), rela(1, 11), rela(u32::MAX, 12)];
        bald_test_support_par::par(|par| {
            assert_eq!(image.exports(par, &wanted), [b"longest".to_vec(), b"ok".to_vec()].into_iter().collect());
            let short = [b"end".as_slice()].into_iter().collect();
            assert!(image.exports(par, &short).is_empty());
            assert_eq!(image.elf.bound_exports(par, 2, &relas, &|at| at == 7), [b"ok".as_slice(), b"longest"]);
        });
    }
}
