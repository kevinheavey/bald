use bald_macho_strtab::{InternedNames, Pending, commit_pending, intern_deferred, intern_hashed};

#[test]
fn direct_and_deferred_names_share_append_offsets() {
    for (collision, reserve) in [(false, 0), (false, 64), (true, 0), (true, 64)] {
        let hash = |bytes: &[u8]| {
            if collision { 7 } else { bald_name_table::hash_bytes(bytes) }
        };
        let mut bytes = vec![0];
        let mut names = InternedNames::default();
        names.reserve(reserve);
        let direct = |bytes: &mut Vec<u8>, names: &mut InternedNames, name: &[u8]| {
            intern_hashed(bytes, names, name, hash(name)).unwrap()
        };
        assert_eq!(direct(&mut bytes, &mut names, b"a"), 1);
        assert_eq!(direct(&mut bytes, &mut names, b"bb"), 3);
        assert_eq!(direct(&mut bytes, &mut names, b"a"), 1);
        // Deferred names hit committed and pending names; unrecorded ones never do.
        let mut pending = Pending::new(bytes.len());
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
                intern_deferred::<true>(&bytes, &mut names, &mut pending, name, hash(name))
            } else {
                intern_deferred::<false>(&bytes, &mut names, &mut pending, name, hash(name))
            };
            assert_eq!(actual.unwrap(), offset);
        }
        bald_test_support_par::par(|par| commit_pending(par, &mut bytes, pending));
        assert_eq!(bytes, b"\0a\0bb\0ccc\0dd\0dd\0e\0");
        assert_eq!(direct(&mut bytes, &mut names, b"ccc"), 6);
        assert_eq!(direct(&mut bytes, &mut names, b"e"), 16);
        assert_eq!(direct(&mut bytes, &mut names, b"dd"), 18);
        assert_eq!(bytes, b"\0a\0bb\0ccc\0dd\0dd\0e\0dd\0");
    }
}

#[test]
fn committed_batches_read_back_every_offset() {
    let inputs: Vec<_> = (0..600).map(|i| format!("symbol_{}", i * 7919 % 317).into_bytes()).collect();
    for collision in [false, true] {
        let hash = |bytes: &[u8]| {
            if collision { 7 } else { bald_name_table::hash_bytes(bytes) }
        };
        let mut bytes = vec![0];
        let mut names = InternedNames::default();
        let mut offsets = Vec::new();
        for name in &inputs[..80] {
            offsets.push((name, intern_hashed(&mut bytes, &mut names, name, hash(name)).unwrap()));
        }
        for chunk in inputs[80..].chunks(37) {
            let mut pending = Pending::new(bytes.len());
            for name in chunk {
                offsets
                    .push((name, intern_deferred::<true>(&bytes, &mut names, &mut pending, name, hash(name)).unwrap()));
            }
            bald_test_support_par::par(|par| commit_pending(par, &mut bytes, pending));
        }
        // 317 distinct names, each stored once with its NUL.
        assert_eq!(bytes.len(), 1 + (0..317).map(|i| format!("symbol_{i}").len() + 1).sum::<usize>());
        for (name, offset) in offsets {
            let start = offset as usize;
            assert_eq!(&bytes[start..start + name.len() + 1], [name.as_slice(), &[0]].concat());
            assert_eq!(intern_hashed(&mut bytes, &mut names, name, hash(name)).unwrap(), offset);
        }
    }
}

#[test]
fn rejected_pending_insert_does_not_publish_a_name_or_move_the_pending_end() {
    fn check<const RECORD: bool>() {
        let mut names = InternedNames::default();
        let mut pending = Pending::new(u32::MAX as usize);
        for _ in 0..2 {
            assert!(intern_deferred::<RECORD>(&[], &mut names, &mut pending, b"x", 7).is_err());
        }
        let mut bytes = vec![0];
        assert_eq!(intern_hashed(&mut bytes, &mut names, b"x", 7).unwrap(), 1);
        let mut pending = Pending::new(u32::MAX as usize);
        // A colliding miss also must leave the collision list unchanged on failure.
        assert!(intern_deferred::<RECORD>(&bytes, &mut names, &mut pending, b"y", 7).is_err());
        assert_eq!(intern_hashed(&mut bytes, &mut names, b"y", 7).unwrap(), 3);
        assert_eq!(bytes, b"\0x\0y\0");
    }
    check::<false>();
    check::<true>();
}

#[test]
fn empty_public_names_keep_the_zero_offset() {
    let mut bytes = vec![0];
    let mut names = InternedNames::default();
    assert_eq!(bald_macho_strtab::intern(&mut bytes, &mut names, b"").unwrap(), 0);
    assert_eq!(bytes, [0]);
}
