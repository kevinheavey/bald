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
