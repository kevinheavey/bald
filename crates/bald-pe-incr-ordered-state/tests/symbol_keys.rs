/// Keys are recorded: one hash for names of every length.
#[test]
fn a_symbol_key_is_the_seeded_hash_of_the_name() {
    let name: Vec<u8> = (0..600u32).map(|i| (i * 7) as u8).collect();
    for len in (0..=260).chain([600]) {
        let expected = twox_hash::XxHash3_128::oneshot_with_seed(0x5045_494e, &name[..len]);
        assert_eq!(bald_pe_incr_ordered_state::symbol_key(&name[..len]), expected, "length {len}");
    }
}
