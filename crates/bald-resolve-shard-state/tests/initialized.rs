use bald_resolve_shard_state::{InitializedGlobals, ShardGlobalId};

#[test]
fn first_visits_fill_every_partial_and_whole_word() {
    for slots in 0..=257u32 {
        let mut ready = InitializedGlobals::new(slots as usize);
        assert_eq!(ready.count(), 0);
        let mut seen = vec![false; slots as usize];
        let order = (0..slots).rev().step_by(3).chain(0..slots).chain((0..slots).rev());
        for index in order {
            let id = ShardGlobalId::from_u32(index);
            assert_eq!(ready.missing(id), !seen[id.index()]);
            if ready.missing(id) {
                seen[id.index()] = true;
                ready.mark(id);
                assert!(!ready.missing(id));
            }
            assert_eq!(ready.count(), seen.iter().filter(|&&x| x).count());
        }
        assert_eq!(ready.count(), slots as usize);
    }
}
