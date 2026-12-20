#![cfg(unix)]
use bald_memory_advice::reservation::{ARENA_ALIGNMENT, Reservation};

#[test]
fn trimming_retains_exactly_the_aligned_arena() {
    for pages in [1, 3, 16] {
        let size = pages * ARENA_ALIGNMENT;
        let region = Reservation::anonymous(size + ARENA_ALIGNMENT).unwrap();
        let expected = region.address().addr().next_multiple_of(ARENA_ALIGNMENT);
        let trimmed = region.trim_for_arena().unwrap();
        assert_eq!(trimmed.address().addr(), expected);
        assert_eq!(trimmed.size(), size);
    }
}

#[test]
fn trimming_requires_a_whole_arena_and_one_page_of_slack() {
    for size in [4096, ARENA_ALIGNMENT, ARENA_ALIGNMENT * 2 - 4096] {
        let region = Reservation::anonymous(size).unwrap();
        assert!(region.trim_for_arena().is_none());
    }
}
