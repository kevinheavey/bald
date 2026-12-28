use bald_dso_definitions::{Definitions, KeyListBuilder, name_hash};
use bald_dso_gnu_hash::{GnuHash, Lookup};
use bald_elf_abi::Sym;
use bald_elf_types::{EM_X86_64, SHN_ABS, STB_GLOBAL, VERSYM_HIDDEN};
use bald_input_storage::LinkStorage;

#[test]
fn one_query_checks_different_versions_and_the_current_map() {
    let null = Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 };
    let def = Sym { st_name: 1, st_info: STB_GLOBAL << 4, st_shndx: SHN_ABS, ..null };
    let symbols = [null, def, def];
    let code = name_hash(b"item");
    // Make every hash pass the bloom filter. Both versions use one bucket.
    #[repr(align(8))]
    struct Table([u8; 36]);
    let mut table = Table([0; 36]);
    let words = [1, 1, 1, 5, u32::MAX, u32::MAX, 1, code & !1, code | 1];
    for (dest, word) in table.0.as_chunks_mut::<4>().0.iter_mut().zip(words) {
        dest.copy_from_slice(&word.to_le_bytes());
    }
    let hash = GnuHash::parse(&table.0, symbols.len(), false).unwrap();
    let indices = [0, 2 | VERSYM_HIDDEN, 3];
    let old = [None, None, Some(b"OLD".as_slice()), Some(b"V".as_slice())];
    let new = [None, None, Some(b"V".as_slice()), Some(b"NEXT".as_slice())];
    let make = |versions| Lookup::new(&symbols, b"\0item\0", Some(&indices), versions, 1, EM_X86_64, Some(hash));
    let before = make(&old);
    let after = make(&new);
    let find = Lookup::query(b"item@V");
    assert_eq!(find(&before), Some(2));
    assert_eq!(find(&after), Some(1));
    for name in [b"".as_slice(), b"item", b"item@V", b"item@OLD", b"item@NEXT", b"item@@V", b"item@", b"@V"] {
        let query = Lookup::query(name);
        assert_eq!(query(&before), before.find(name));
        assert_eq!(query(&after), after.find(name));
    }

    let storage = LinkStorage::new();
    let mut keys = KeyListBuilder::with_capacity(2);
    keys.push(b"item", 1, true, old[2]);
    keys.push(b"item", 2, false, old[3]);
    let mut defs = bald_test_support_par::par(|par| Definitions::lazy(par, &storage, before, &[], &[], true, keys));
    let provides = Definitions::provides(b"item@V");
    assert!(provides(&defs));
    assert!(defs.map_mut().remove(b"item@V".as_slice()).is_some());
    assert!(!provides(&defs));
    assert!(Definitions::provides(b"item@OLD")(&defs));

    // A literal '@' disables the GNU table. The map can still contain that exact name.
    let literal = Lookup::new(&symbols, b"\0item@V\0", None, &[], 1, EM_X86_64, Some(hash));
    assert!(!literal.hashed());
    let mut keys = KeyListBuilder::with_capacity(2);
    keys.push(b"item@V", 1, false, None);
    keys.push(b"item@V", 2, false, None);
    let defs = bald_test_support_par::par(|par| Definitions::lazy(par, &storage, literal, &[], &[], true, keys));
    assert!(provides(&defs));
    assert!(!Definitions::provides(b"item")(&defs));
}
