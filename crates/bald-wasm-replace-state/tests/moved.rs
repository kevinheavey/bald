use bald_wasm_replace_state::{Object, State, follow, follow_members};
use std::path::{Path, PathBuf};

const A: &str = "one.a(at 8:unit.o)";
const B: &str = "one.a(at 80:unit.o)";
const C: &str = "two.a(at 8:unit.o)";

fn sample() -> State {
    let objects = [(A, 10), (B, 11), (C, 12), ("loose.o", 0)].map(|(name, content)| Object {
        name: name.into(),
        content,
        ..Object::default()
    });
    State { output: (1, 2), objects: objects.into(), ..State::default() }
}

fn stamp(output: &Path) -> (u64, u64) {
    let (_, id) = bald_input_cache_io::stat_path(output).unwrap();
    (id.size, id.mtime_ns)
}

fn note(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".wasm-replace-moved")
}

#[test]
fn edits_compose_across_archives_loose_patches_and_reverts() {
    let dir = tempfile::tempdir().unwrap();
    let (cache, out) = (dir.path().join("cache"), dir.path().join("out"));
    let mut expected = sample();
    expected.save(&cache);
    let initial = std::fs::read(State::path(&cache)).unwrap();
    for (i, edits) in [
        vec![(A, 10, 20), (C, 12, 21)],
        vec![],
        vec![(A, 20, 22), (B, 11, 23)],
        vec![(B, 23, 11), (C, 21, 12)],
        vec![],
        vec![(A, 22, 10)],
    ]
    .into_iter()
    .enumerate()
    {
        std::fs::write(&out, vec![1; i + 2]).unwrap();
        if edits.is_empty() {
            follow(&cache, expected.output, &out);
        } else {
            let changes = edits.iter().map(|&(name, from, to)| (name.to_owned(), from, to)).collect();
            follow_members(&cache, expected.output, &out, changes);
        }
        for (name, _, to) in edits {
            expected.objects.iter_mut().find(|o| o.name == name).unwrap().content = to;
        }
        expected.output = stamp(&out);
        assert_eq!(State::load(&cache).unwrap(), expected);
        assert_eq!(std::fs::read(State::path(&cache)).unwrap(), initial);
    }
    // Back to the old format once there is nothing but the stamp.
    assert_eq!(std::fs::read(note(&cache)).unwrap().len(), 40);
}

#[test]
fn a_repeated_stamp_cannot_leave_the_original_hash_looking_current() {
    let dir = tempfile::tempdir().unwrap();
    let (cache, out) = (dir.path().join("cache"), dir.path().join("out"));
    std::fs::write(&out, b"abc").unwrap();
    let mut state = sample();
    state.output = stamp(&out);
    state.save(&cache);
    follow_members(&cache, state.output, &out, vec![(A.into(), 10, 19)]);
    state.objects[0].content = 19;
    assert!(!note(&cache).exists());
    assert_eq!(State::load(&cache).unwrap(), state);
}

#[test]
fn member_notes_require_unique_originals_and_a_continuous_history() {
    let dir = tempfile::tempdir().unwrap();
    let (cache, out) = (dir.path().join("cache"), dir.path().join("out"));
    std::fs::write(&out, b"abc").unwrap();
    let state = sample();
    for (name, before) in [("other.o", 10), ("loose.o", 0), (A, 11)] {
        state.save(&cache);
        follow_members(&cache, state.output, &out, vec![(name.into(), before, 20)]);
        assert!(State::load(&cache).is_none());
    }
    let mut duplicate = state.clone();
    duplicate.objects.push(duplicate.objects[0].clone());
    duplicate.save(&cache);
    follow_members(&cache, state.output, &out, vec![(A.into(), 10, 20)]);
    assert!(State::load(&cache).is_none());

    state.save(&cache);
    follow_members(&cache, state.output, &out, vec![(A.into(), 10, 20)]);
    let previous = stamp(&out);
    std::fs::write(&out, b"abcd").unwrap();
    follow_members(&cache, previous, &out, vec![(A.into(), 15, 25)]);
    assert!(State::load(&cache).is_none());
}

#[test]
fn stale_and_corrupt_member_notes_cannot_override_a_new_state() {
    let dir = tempfile::tempdir().unwrap();
    let (cache, out) = (dir.path().join("cache"), dir.path().join("out"));
    std::fs::write(&out, b"abc").unwrap();
    let mut state = sample();
    state.save(&cache);
    follow_members(&cache, state.output, &out, vec![(A.into(), 10, 20)]);
    let path = note(&cache);
    let valid = std::fs::read(&path).unwrap();
    for i in 0..valid.len() {
        let mut bytes = valid.clone();
        bytes[i] ^= 16;
        std::fs::write(&path, bytes).unwrap();
        assert!(State::load(&cache).is_none());
    }
    for n in [0, 7, 8, 24, 40, valid.len() - 1] {
        std::fs::write(&path, &valid[..n]).unwrap();
        assert!(State::load(&cache).is_none());
    }
    state.output.0 += 7;
    state.save(&cache);
    std::fs::write(&path, valid).unwrap();
    assert_eq!(State::load(&cache).unwrap(), state);
}

#[test]
fn checksummed_member_notes_must_have_one_complete_record_per_name() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    sample().save(&cache);
    let bytes = std::fs::read(State::path(&cache)).unwrap();
    let sum = bytes.last_chunk::<8>().unwrap();
    for (count, records) in [
        (2, &[(10, 20), (10, 30)][..]),
        (1, &[(0, 20)][..]),
        (1, &[(10, 0)][..]),
        (u64::MAX, &[][..]),
        (1, &[(10, 20), (10, 21)][..]),
    ] {
        let mut encoded = bald_cache_codec::Checksum::<0>::new(&[]);
        encoded.bytes(b"BWAMOVE2");
        encoded.bytes(sum);
        encoded.word(7);
        encoded.word(8);
        encoded.word(count);
        for &(from, to) in records {
            encoded.blob(A.as_bytes());
            encoded.word(from);
            encoded.word(to);
        }
        std::fs::write(note(&cache), encoded.seal()).unwrap();
        assert!(State::load(&cache).is_none());
    }
}
