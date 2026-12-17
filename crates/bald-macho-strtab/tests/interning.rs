use bald_macho_strtab::StringTable;

#[test]
fn direct_and_deferred_names_share_append_offsets() {
    for (collision, reserve) in [(false, 0), (false, 64), (true, 0), (true, 64)] {
        let hash = |bytes: &[u8]| {
            if collision { 7 } else { bald_name_table::hash_bytes(bytes) }
        };
        let mut table = StringTable::default();
        table.reserve_names(reserve);
        let direct = |table: &mut StringTable, name: &[u8]| table.intern_hashed(name, hash(name)).unwrap();
        assert_eq!(direct(&mut table, b"a"), 1);
        assert_eq!(direct(&mut table, b"bb"), 3);
        assert_eq!(direct(&mut table, b"a"), 1);
        // Deferred names hit committed and pending names; unrecorded ones never do.
        let mut pending = table.defer();
        for (name, record, offset) in [
            (b"ccc".as_slice(), true, 6),
            (b"a", true, 1),
            (b"ccc", false, 6),
            (b"dd", false, 10),
            (b"dd", false, 13),
            (b"e", true, 16),
            (b"bb", false, 3),
        ] {
            let actual = if record {
                pending.intern::<true>(name, hash(name))
            } else {
                pending.intern::<false>(name, hash(name))
            };
            assert_eq!(actual.unwrap(), offset);
        }
        table = bald_test_support_par::par(|par| pending.commit(par));
        assert_eq!(direct(&mut table, b"ccc"), 6);
        assert_eq!(direct(&mut table, b"e"), 16);
        assert_eq!(direct(&mut table, b"dd"), 18);
        assert_eq!(table.into_bytes(), b"\0a\0bb\0ccc\0dd\0dd\0e\0dd\0");
    }
}

#[test]
fn committed_batches_read_back_every_offset() {
    let inputs: Vec<_> = (0..600).map(|i| format!("symbol_{}", i * 7919 % 317).into_bytes()).collect();
    for collision in [false, true] {
        let hash = |bytes: &[u8]| {
            if collision { 7 } else { bald_name_table::hash_bytes(bytes) }
        };
        let mut table = StringTable::default();
        let mut offsets = Vec::new();
        for name in &inputs[..80] {
            offsets.push((name, table.intern_hashed(name, hash(name)).unwrap()));
        }
        for chunk in inputs[80..].chunks(37) {
            let mut pending = table.defer();
            for name in chunk {
                offsets.push((name, pending.intern::<true>(name, hash(name)).unwrap()));
            }
            table = bald_test_support_par::par(|par| pending.commit(par));
        }
        for &(name, offset) in &offsets {
            assert_eq!(table.intern_hashed(name, hash(name)).unwrap(), offset);
        }
        let bytes = table.into_bytes();
        // 317 distinct names, each stored once with its NUL.
        assert_eq!(bytes.len(), 1 + (0..317).map(|i| format!("symbol_{i}").len() + 1).sum::<usize>());
        for (name, offset) in offsets {
            let start = offset as usize;
            assert_eq!(&bytes[start..start + name.len() + 1], [name.as_slice(), &[0]].concat());
        }
    }
}

#[test]
fn empty_public_names_keep_the_zero_offset() {
    let mut table = StringTable::default();
    assert_eq!(table.intern(b"").unwrap(), 0);
    assert_eq!(table.into_bytes(), [0]);
}

#[test]
fn uneven_batches_match_serial_append_after_a_prefix() {
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        // The other names and all 13 terminators total 25 bytes.
        for size in [0, 16_384 - 25, 16_385 - 25, 76_000] {
            let long = vec![b'x'; size];
            // Four groups of 4, 4, 4 and 1. Empty names still need a terminator.
            let names = [b"".as_slice(), b"a", b"bc", b"", &long, b"d", b"e\0f", b"g", b"h", b"i", b"", b"jk", b""];
            let mut serial = StringTable::default();
            let mut table = StringTable::default();
            serial.append(b"prefix").unwrap();
            table.append(b"prefix").unwrap();
            let mut pending = table.defer();
            for name in names {
                assert_eq!(pending.intern::<false>(name, 0).unwrap(), serial.append(name).unwrap());
            }
            let actual = bald_test_support_par::install(&pool, |par| pending.commit(par));
            assert_eq!(actual.into_bytes(), serial.into_bytes());
        }
    }
}
