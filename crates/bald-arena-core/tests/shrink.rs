use bald_arena_core::{AlignArena, StorageOwner};

#[test]
fn shrinking_scrubs_the_padding_a_later_growth_hands_out() {
    let storage = StorageOwner::new();
    let arena = AlignArena::new();
    for (used, dirtied) in [(9, 16), (9, 9), (0, 11), (8, 13), (16, 16)] {
        let buf = arena.alloc(&storage, 16);
        buf[..dirtied].fill(0xff);
        // SAFETY: this is the complete latest allocation. The untouched tail is zero.
        let buf = unsafe { arena.shrink_last(buf, used, dirtied) };
        assert_eq!(buf.len(), used);
        // SAFETY: shrinking retained the complete latest allocation with no tail borrows.
        let buf = unsafe { arena.grow_last(buf.into(), 64).expect("room in the block").as_mut() };
        assert!(buf[..used].iter().all(|&b| b == 0xff));
        assert!(buf[used..].iter().all(|&b| b == 0), "{buf:?}");
    }
}
