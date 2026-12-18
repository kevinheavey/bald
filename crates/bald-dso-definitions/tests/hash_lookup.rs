use bald_dso_definitions::{Definitions, KeyListBuilder, name_hash};
use bald_dso_gnu_hash::{GnuHash, Lookup};
use bald_elf_abi::Sym;
use bald_elf_types::{EM_X86_64, SHN_ABS, STB_GLOBAL};
use bald_input_storage::LinkStorage;
use std::mem::MaybeUninit;

#[test]
fn hashed_and_plain_keys_agree_before_and_after_an_edit() {
    // One ELF32 bucket. Both names pass its bloom filter, but only one
    // definition is visible. A miss must still compare the name.
    #[repr(align(4))]
    struct Table([u8; 32]);
    let mut table = Table([0; 32]);
    let words = [1, 1, 1, 5, u32::MAX, 1, name_hash(b"live") & !1, name_hash(b"hidden") | 1];
    for (dest, word) in table.0.as_chunks_mut::<4>().0.iter_mut().zip(words) {
        dest.copy_from_slice(&word.to_le_bytes());
    }
    let null = Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 };
    let live = Sym { st_name: 1, st_info: STB_GLOBAL << 4, st_shndx: SHN_ABS, ..null };
    let symbols = [null, live, Sym { st_name: 6, st_other: 2, ..live }];
    let hash = GnuHash::parse(&table.0, symbols.len(), true).unwrap();
    for table in [Some(hash), None] {
        let lookup = Lookup::new(&symbols, b"\0live\0hidden\0", None, &[], 1, EM_X86_64, table);
        assert_eq!(lookup.hashed(), table.is_some());
        assert!(lookup.visible(1).is_some());
        assert!(lookup.visible(2).is_none());
        let storage = LinkStorage::new();
        let mut records = [MaybeUninit::uninit(); 3];
        let mut keys = KeyListBuilder::with_capacity(1);
        keys.push(b"live", 1, false, None);
        let mut defs = bald_test_support_par::par(|par| {
            Definitions::lazy(par, &storage, lookup, &mut records, &[], &[], true, keys)
        });
        for name in [b"live".as_slice(), b"hidden", b"absent"] {
            assert_eq!(defs.contains_key_hashed(name, name_hash(name)), name == b"live");
            assert_eq!(defs.contains_key(name), name == b"live");
        }
        std::thread::scope(|scope| {
            let lookup = scope.spawn(|| *defs.get(b"live").unwrap());
            bald_test_support_par::par(|par| {
                let mut rows = defs.iter(par);
                let (key, record) = rows.next().unwrap();
                assert_eq!(*key, b"live");
                assert!(std::ptr::eq(*record, lookup.join().unwrap()));
                assert!(rows.next().is_none());
            });
        });
        defs.map_mut().remove(b"live".as_slice());
        assert!(!defs.contains_key(b"live"));
        assert!(!defs.contains_key_hashed(b"live", name_hash(b"live")));
    }
}
