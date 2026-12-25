use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::{Name, Object, Region, State};

#[test]
fn restored_areas_have_representable_ends_and_fit_their_reservations() {
    let base = u64::MAX - 8;
    let full = Area::new(base, base, 8, 8).unwrap();
    assert_eq!(size_of::<Area>(), size_of::<[u64; 4]>());
    assert_eq!(full.end(), u64::MAX);
    assert_eq!(full.cursor().next(), u64::MAX);
    assert_eq!(full.with_used(9), None);
    assert_eq!(full.used(), 8);
    let mut tail = vec![1; 4];
    let area = full.with_used(0).unwrap().finish_eh_frame(&mut tail).unwrap();
    assert_eq!(area.used(), 4);
    assert_eq!(full.finish_eh_frame(&mut tail), None);
    assert_eq!(Area::new(0, 0, u64::MAX, u64::MAX).unwrap().finish_eh_frame(&mut tail), None);
    assert_eq!(tail, [1, 1, 1, 1, 0, 0, 0, 0]);
    let state = State { code: full, ..State::default() };
    let encoded = state.encode();
    assert_eq!(State::decode(&encoded), Some(state));
    let words = [base, base, 8, 8];
    assert_eq!(&encoded[32..64], &words.map(u64::to_le_bytes).concat());
    for (field, invalid) in [(0, base + 1), (1, base + 1), (2, 9)] {
        let mut bad = words;
        bad[field] = invalid;
        let [vaddr, offset, used, capacity] = bad;
        assert!(Area::new(vaddr, offset, used, capacity).is_none());
        let mut bytes = encoded.clone();
        bytes[32..64].copy_from_slice(&bad.map(u64::to_le_bytes).concat());
        let (body, checksum) = bytes.split_at_mut(encoded.len() - 4);
        checksum.copy_from_slice(&bald_input_cache_check::blob_identity(body).1.to_le_bytes());
        assert!(State::decode(&bytes).is_none());
    }
}

#[test]
fn synthetic_and_real_owner_words_round_trip_without_migration() {
    let owners = [u32::MAX, 0, u32::MAX, u32::MAX - 1];
    let objects = owners.into_iter().map(|owner| Object { owner, ..Object::default() }).collect();
    let state = State { objects, ..State::default() };
    assert_eq!(State::decode(&state.encode()), Some(state));
}

#[test]
fn states_round_trip() {
    let state = State {
        generation: [7; 16],
        output_size: 12345,
        original_symbols: [1, 2, 3, 4, 5],
        code: Area::new(0x10_0000, 0x2000, 64, 4096).unwrap(),
        regions: vec![Region { name: b".symtab".to_vec(), offset: 1, size: 2, capacity: 3, origin: 4, origin_size: 5 }],
        objects: vec![Object {
            key: "lib.a(x.o)".into(),
            hash: 9,
            ranges: vec![(0x1000, 16, true)],
            tls: vec![(0x8000, 4)],
            locals: vec![b"old_helper".to_vec()],
            outside: vec![(b"nothing".to_vec(), 0x9200)],
            names: vec![Name {
                name: b"f".to_vec(),
                address: bald_elf_replace_state::EntryAddress(0x1000),
                room: 16,
                function: true,
                weak: true,
                visibility: 2,
                shared: true,
                body: bald_elf_replace_state::BodyAddress(0x9000),
            }],
            undefined: vec![b"archive_function".to_vec(), b"optional".to_vec()],
            weak_undefined: vec![b"optional".to_vec()],
            spare: vec![b"inline_copy".to_vec()],
            ahead: vec![b"inline".to_vec()],
            behind: vec![b"later.o".to_vec()],
            used: vec![b"called".to_vec()],
            gnu_calls: Some(Box::new(vec![(3, 17, 29), (7, 41, 53)])),
            owner: 7,
            outdated: true,
            debug: vec![(b".debug_info".to_vec(), 6, 7)],
            present: Some(vec![(3, 0x9000)]),
            tls_shape: 7,
            tls_uses: 8,
            tls_read: vec![(1, (5, 6, 7)), (0x42, (0, 3, 0))],
            quiet: 11,
            placed: vec![(4, 0x9100)],
            notes: 9,
        }],
        empty_abbreviations: Some(8),
        dynamic: [Area::new(0x100, 0x200, 0x10, 0x100).unwrap(); 5],
        bounds_unused: true,
        shared_ownership: true,
        unchanged: std::sync::Arc::new(vec![("lib.rlib(a.o)".into(), 9)]),
        ..State::default()
    };
    assert_eq!(State::decode(&state.encode()), Some(state.clone()));
    // A byte damaged on disk leaves a state that still takes apart,
    // with another address in it: none is read.
    let whole = state.encode();
    for at in 0..whole.len() {
        for damage in [0, whole[at] ^ 1, whole[at] ^ 0x80] {
            let mut damaged = whole.clone();
            damaged[at] = damage;
            assert!(damaged == whole || State::decode(&damaged).is_none(), "byte {at} as {damage:#x}");
        }
    }
    assert!(State::decode(&whole[..whole.len() - 1]).is_none());
    let mut empty = state;
    empty.objects[0].gnu_calls = Some(Box::default());
    assert_eq!(State::decode(&empty.encode()), Some(empty.clone()));
    empty.objects[0].gnu_calls = None;
    assert_eq!(State::decode(&empty.encode()), Some(empty));
    assert_eq!(State::decode(b"BALDERPY"), None);
}

#[test]
fn remembered_members_stay_sorted_with_the_latest_hash_and_placed_ones_dropped() {
    let known = |pairs: &[(&str, u64)]| pairs.iter().map(|&(key, hash)| (key.to_owned(), hash)).collect::<Vec<_>>();
    let mut state = State {
        unchanged: std::sync::Arc::new(known(&[("a.rlib(a.o)", 1), ("a.rlib(c.o)", 3), ("b.rlib(p.o)", 5)])),
        objects: vec![Object { key: "b.rlib(p.o)".into(), ..Object::default() }],
        ..State::default()
    };
    state.remember(known(&[("a.rlib(b.o)", 2), ("a.rlib(a.o)", 7)]));
    assert_eq!(*state.unchanged, known(&[("a.rlib(a.o)", 7), ("a.rlib(b.o)", 2), ("a.rlib(c.o)", 3)]));
    // Nothing new and nothing placed among them: the shared list is kept.
    state.objects.clear();
    let shared = state.unchanged.clone();
    state.remember(Vec::new());
    assert!(std::sync::Arc::ptr_eq(&shared, &state.unchanged));
}
