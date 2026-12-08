use bald_elf_replace_spans::Own;

#[test]
fn a_wrapping_alignment_or_request_never_consumes_the_room() {
    let mut own = Own::default();
    own.give(0, u64::MAX - 7, 7);
    assert_eq!(own.take(&[0], 1, 16), None);
    assert_eq!(own.take(&[0], 7, 8), Some(u64::MAX - 7));

    own.give(0, 1, u64::MAX - 1);
    assert_eq!(own.take(&[0], u64::MAX - 1, 8), None);
    assert_eq!(own.take(&[0], u64::MAX - 1, 0), Some(1));

    own.give(0, u64::MAX - 3, 3);
    assert_eq!(own.take(&[0], 2, u64::MAX - 1), None);
    assert_eq!(own.take(&[0], 1, u64::MAX - 1), Some(u64::MAX - 1));
}

#[test]
fn an_unrepresentable_room_cannot_be_reused() {
    let mut own = Own::default();
    own.give(0, u64::MAX - 1, 2);
    assert_eq!(own.take(&[0], 1, 1), None);
}

#[test]
fn each_kind_searches_at_most_64_size_eligible_rooms_in_best_fit_order() {
    let mut own = Own::default();
    own.give(0, 0, 1);
    for i in 0..64 {
        own.give(0, 1 + 32 * i, 8);
    }
    own.give(0, 2048, 8);
    own.give(1, 4096, 16);
    assert_eq!(own.take(&[0], 8, 8), None);
    assert_eq!(own.take(&[0, 1], 8, 8), Some(4096));
    assert_eq!(own.take(&[0], 8, 1), Some(1));
    assert_eq!(own.take(&[0], 8, 8), Some(2048));
    assert_eq!(own.take(&[0], 1, 1), Some(0));
}

#[test]
fn only_suffixes_of_at_least_16_bytes_are_reused() {
    for (room, expected) in [(24, None), (25, Some(12))] {
        let mut own = Own::default();
        own.give(0, 3, room);
        assert_eq!(own.take(&[0], 6, 6), Some(6));
        assert_eq!(own.take(&[0], 1, 1), expected);
    }
}

#[test]
fn a_new_room_can_satisfy_a_previous_miss_in_that_kind() {
    let mut own = Own::default();
    own.give(0, 1, 8);
    assert_eq!(own.take(&[0], 8, 8), None);
    assert_eq!(own.take(&[0], 8, 8), None);
    own.give(0, 16, 8);
    assert_eq!(own.take(&[0], 8, 8), Some(16));
    assert_eq!(own.take(&[0], 8, 1), Some(1));
}
