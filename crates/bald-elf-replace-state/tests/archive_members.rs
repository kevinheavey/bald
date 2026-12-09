use bald_elf_replace_state::State;

#[test]
fn membership_round_trips_even_when_empty() {
    let legacy = State::default().encode();
    assert_eq!(State::decode(&legacy).unwrap().selected_members, None);
    for members in [vec![], vec!["libcycle.a(b.o)".into(), "libcycle.a(a.o)".into()]] {
        let state = State { selected_members: Some(members), ..State::default() };
        let bytes = state.encode();
        assert_ne!(bytes, legacy);
        assert_eq!(State::decode(&bytes), Some(state));
        let mut damaged = bytes;
        let trailer = legacy.len() - 8;
        damaged[trailer] ^= 1;
        assert!(State::decode(&damaged).is_none());
    }
}

#[test]
fn cancellation_or_staging_failure_preserves_the_published_ledger() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    let published = bald_elf_replace_state::beside(&cache);
    let previous = State { selected_members: Some(vec!["lib.a(old.o)".into()]), ..State::default() };
    let next = State { selected_members: Some(Vec::new()), ..State::default() };
    assert!(previous.save(&cache));
    assert!(next.stage(&cache));
    assert_eq!(std::fs::read(&published).unwrap(), previous.encode());
    assert!(!next.publish_stage(&cache, false));
    assert_eq!(std::fs::read(&published).unwrap(), previous.encode());
    assert!(next.save(&cache));
    std::fs::create_dir(dir.path().join("cache.elf-replace.tmp")).unwrap();
    assert!(!previous.save(&cache));
    assert_eq!(std::fs::read(&published).unwrap(), next.encode());
}
