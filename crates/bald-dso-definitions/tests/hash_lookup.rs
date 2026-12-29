use bald_dso_definitions::{Definitions, KeyListBuilder, Version, name_hash};
use bald_dso_gnu_hash::{GnuHash, Lookup};
use bald_elf_abi::Sym;
use bald_elf_types::{EM_X86_64, SHN_ABS, STB_GLOBAL, VERSYM_HIDDEN};
use bald_input_storage::LinkStorage;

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
        let mut keys = KeyListBuilder::with_capacity(1);
        keys.push(b"live", 1, false, None);
        let mut defs = bald_test_support_par::par(|par| Definitions::lazy(par, &storage, lookup, &[], &[], true, keys));
        for name in [b"live".as_slice(), b"hidden", b"absent"] {
            assert_eq!(defs.contains_key_hashed(name, name_hash(name)), name == b"live");
            assert_eq!(defs.lists_base_key(name), table.is_some() && name == b"live");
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
        assert_eq!(defs.base_key_slice().is_some(), table.is_some());
        defs.map_mut().remove(b"live".as_slice());
        assert!(defs.base_key_slice().is_none());
        assert!(!defs.lists_base_key(b"live"));
        assert!(!defs.contains_key(b"live"));
        assert!(!defs.contains_key_hashed(b"live", name_hash(b"live")));
        assert!(matches!(defs.version_of_with(b"live", || unreachable!()), Version::Missing));
    }
}

#[test]
fn growing_version_storage_preserves_names_and_owners_in_one_or_more_runs() {
    let names = b"\0alpha\0beta\0gamma\0";
    let null = Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 };
    let def = |st_name| Sym { st_name, st_info: STB_GLOBAL << 4, st_shndx: SHN_ABS, ..null };
    let symbols = [null, def(1), def(7), def(12)];
    let indices = [0, 2, 3 | VERSYM_HIDDEN, 1];
    // The second version exceeds even the largest reservation for this table.
    let long = [b'Y'; 1024];
    let versions = [None, None, Some(b"X".as_slice()), Some(long.as_slice())];
    let beta = [b"beta@".as_slice(), &long].concat();
    let want = [(b"alpha".as_slice(), 1), (b"gamma", 3), (b"alpha@X", 1), (beta.as_slice(), 2)];
    #[repr(align(4))]
    struct Table([u8; 36]);
    let mut table = Table([0; 36]);
    let words = [1, 1, 1, 5, u32::MAX, 1, name_hash(b"alpha") & !1, name_hash(b"beta") & !1, name_hash(b"gamma") | 1];
    for (dest, word) in table.0.as_chunks_mut::<4>().0.iter_mut().zip(words) {
        dest.copy_from_slice(&word.to_le_bytes());
    }
    let hash = GnuHash::parse(&table.0, symbols.len(), true).unwrap();
    let lookup = Lookup::new(&symbols, names, Some(&indices), &versions, 1, EM_X86_64, Some(hash));
    bald_test_support_par::par(|par| {
        for width in [47, 48, 111, 112] {
            for (split, empty) in [(false, false), (true, false), (true, true)] {
                let run = |n| KeyListBuilder::for_run(n, 3, 3 * width, true);
                let mut keys = run(if split { 1 } else { 3 });
                keys.push(b"alpha", 1, false, versions[2]);
                let mut rest = run(2);
                let tail = if split { &mut rest } else { &mut keys };
                tail.push(b"beta", 2, true, versions[3]);
                tail.push(b"gamma", 3, false, None);
                if empty {
                    keys.append(KeyListBuilder::with_capacity(0));
                }
                if split {
                    keys.append(rest);
                }
                let storage = LinkStorage::new();
                let defs = Definitions::lazy(par, &storage, lookup, &[], &[], true, keys);
                let version = |name| defs.version_of_with(name, || name_hash(name));
                assert!(version(b"alpha").matches(b"X"));
                // A versioned spelling finds the same symbol as its base,
                // but cannot stand in for its base key.
                assert!(defs.lists_base_key(b"alpha"));
                assert!(defs.lists_base_key(b"gamma"));
                assert!(!defs.lists_base_key(b"alpha@X"));
                assert!(!defs.lists_base_key(&beta));
                assert!(version(b"alpha@X").matches(b"X"));
                assert!(matches!(version(b"beta"), Version::Missing));
                assert!(version(&beta).matches(&long));
                assert!(matches!(version(b"gamma"), Version::Unversioned));
                assert!(matches!(version(b"gone"), Version::Missing));
                assert_eq!(defs.key_count(), want.len());
                assert_eq!(defs.base_key_slice().unwrap(), [b"alpha".as_slice(), b"gamma"]);
                for (i, &pair) in want.iter().enumerate() {
                    assert!(Definitions::lists_key(pair.0, i >= 2)(&defs));
                    assert!(!Definitions::lists_key(pair.0, i < 2)(&defs));
                    assert_eq!(defs.key_at(i), Some(pair));
                }
            }
        }
    });
}

#[test]
fn base_names_share_version_storage_only_in_large_paired_runs() {
    // Split around the cutoff, then mix a hidden symbol and a plain
    // definition. In the last run the two key counts still match.
    const SIZES: [usize; 3] = [511, 512, 514];
    const TOTAL: usize = 511 + 512 + 514;
    let null = Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 };
    let mut symbols = vec![null];
    let mut names = vec![0];
    let mut indices = vec![0];
    let mut words = vec![1, 1, 1, 5, u32::MAX, 1];
    let mut offsets = Vec::new();
    for i in 1..=TOTAL {
        let start = names.len();
        symbols.push(Sym { st_name: start as u32, st_info: STB_GLOBAL << 4, st_shndx: SHN_ABS, ..null });
        let name = format!("export_{i:04}");
        names.extend(name.as_bytes());
        offsets.push(start..names.len());
        names.push(0);
        indices.push(match TOTAL - i {
            0 => 1,
            1 => 2 | VERSYM_HIDDEN,
            _ => 2,
        });
        words.push((name_hash(name.as_bytes()) & !1) | u32::from(i == TOTAL));
    }

    #[repr(align(4))]
    struct Table([u8; 4 * (TOTAL + 6)]);
    let mut table = Table([0; 4 * (TOTAL + 6)]);
    for (dest, word) in table.0.as_chunks_mut::<4>().0.iter_mut().zip(words) {
        dest.copy_from_slice(&word.to_le_bytes());
    }
    let hash = GnuHash::parse(&table.0, symbols.len(), true).unwrap();
    let versions = [None, None, Some(b"V".as_slice())];
    let lookup = Lookup::new(&symbols, &names, Some(&indices), &versions, 1, EM_X86_64, Some(hash));
    let mut keys = KeyListBuilder::with_capacity(0);
    let mut at = 0;
    for size in SIZES {
        let mut run = KeyListBuilder::for_run(size, TOTAL, names.len(), true);
        for _ in 0..size {
            let name = &names[offsets[at].clone()];
            at += 1;
            let index = indices[at];
            run.push(name, at, index & VERSYM_HIDDEN != 0, versions[(index & !VERSYM_HIDDEN) as usize]);
        }
        keys.append(run);
    }

    let storage = LinkStorage::new();
    let defs = bald_test_support_par::par(|par| Definitions::lazy(par, &storage, lookup, &[], &[], true, keys));
    let base_count = TOTAL - 1;
    assert_eq!(defs.key_count(), 2 * base_count);
    for i in 0..base_count {
        let owner = if i == TOTAL - 2 { TOTAL } else { i + 1 };
        let (base, index) = defs.key_at(i).unwrap();
        let (qualified, symbol) = defs.key_at(base_count + i).unwrap();
        assert_eq!((base, index), (&names[offsets[owner - 1].clone()], owner));
        assert_eq!(qualified.strip_suffix(b"@V"), Some(&names[offsets[i].clone()]));
        assert_eq!(symbol, i + 1);
        assert_eq!(base.as_ptr() == qualified.as_ptr(), (SIZES[0]..SIZES[0] + SIZES[1]).contains(&i));
    }
}
