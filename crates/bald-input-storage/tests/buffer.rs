use bald_input_storage::LinkStorage;

#[test]
fn only_the_latest_allocation_grows_and_its_tail_is_zero() {
    LinkStorage::new().with_arena(|arena| {
        let mut buf = arena.image(13);
        buf.bytes().fill(0xff);
        assert!(buf.grow(100), "room in the block");
        assert_eq!(buf.len(), 100);
        assert!(buf.bytes()[..13].iter().all(|&b| b == 0xff));
        assert!(buf.bytes()[13..].iter().all(|&b| b == 0));
        buf.bytes()[13..].fill(1);
        let address = buf.bytes().as_ptr();
        let kept = buf.finish(9);
        assert_eq!(kept, &[0xff; 9]);
        let mut next = arena.image(80);
        assert_eq!(next.bytes().as_ptr(), address.wrapping_add(16));
        assert_eq!(next.bytes(), &[0; 80]);
        let mut last = arena.image(8);
        assert!(!next.grow(120));
        assert!(last.grow(16));
    });
}

#[test]
fn returning_a_prefix_leaves_an_intervening_allocation_intact() {
    let storage = LinkStorage::new();
    storage.with_arena(|arena| {
        let mut first = arena.image(128);
        first.bytes().fill(7);
        let next = storage.with_arena(|nested| nested.alloc(8));
        next.fill(9);
        assert_eq!(first.finish(5), &[7; 5]);
        arena.alloc(128).fill(0);
        assert_eq!(next, &[9; 8]);
    });
}

#[test]
fn changing_links_prevents_growth_and_preserves_the_original() {
    let storage = LinkStorage::new();
    let other = LinkStorage::new();
    storage.with_arena(|arena| {
        let mut first = arena.image(8);
        first.bytes().fill(3);
        other.with_arena(|next| next.alloc(8).fill(9));
        assert!(!first.grow(32));
        assert_eq!(first.bytes(), &[3; 8]);
    });
}

#[test]
fn a_short_probe_can_be_grown_without_exposing_dirty_bytes() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
    let expected = std::fs::read(&path).unwrap();
    let file = std::fs::File::open(&path).unwrap();
    LinkStorage::new().with_arena(|arena| {
        let size = expected.len() + 512;
        let mut buf = arena.read_buffer(&file, size, None).unwrap();
        assert_eq!(buf.len(), expected.len());
        assert!(buf.grow(size));
        assert_eq!(&buf.bytes()[..expected.len()], expected.as_slice());
        assert_eq!(&buf.bytes()[expected.len()..], &[0; 512]);
    });
}

#[test]
fn growth_failure_keeps_the_original_bytes_and_cursor() {
    LinkStorage::new().with_arena(|arena| {
        let mut buf = arena.image(15);
        buf.bytes().fill(0x19);
        let start = buf.bytes().as_ptr();
        assert!(!buf.grow(14));
        assert!(!buf.grow(128 * 1024 * 1024));
        assert_eq!(buf.bytes(), &[0x19; 15]);
        assert_eq!(arena.alloc(1).as_ptr(), start.wrapping_add(16));
    });
}

#[test]
fn a_buffer_moved_through_a_function_can_grow_and_finish() {
    fn resize<'link>(mut buf: bald_input_storage::ArenaBuffer<'_, 'link>) -> &'link [u8] {
        assert!(buf.grow(96));
        buf.bytes()[9..].fill(4);
        buf.finish(13)
    }

    LinkStorage::new().with_arena(|arena| {
        let mut buf = arena.image(9);
        buf.bytes().fill(2);
        let kept = resize(buf);
        assert_eq!(&kept[..9], &[2; 9]);
        assert_eq!(&kept[9..], &[4; 4]);
        assert_eq!(arena.alloc(80), &[0; 80]);
    });
}

#[test]
fn prefix_access_tracks_the_furthest_write_and_scrubs_only_released_bytes() {
    LinkStorage::new().with_arena(|arena| {
        let mut buf = arena.image(128);
        assert!(buf.prefix(129).is_none());
        buf.prefix(75).unwrap().fill(0xff);
        buf.prefix(6).unwrap().fill(1);
        assert!(buf.grow(160));
        let bytes = buf.finish(9);
        assert_eq!(bytes, &[1, 1, 1, 1, 1, 1, 255, 255, 255]);
        let next = arena.alloc(144);
        assert_eq!(next.as_ptr(), bytes.as_ptr().wrapping_add(16));
        assert_eq!(next, &[0; 144]);
    });
}

#[test]
fn an_empty_buffer_cannot_extend_over_a_later_allocation() {
    LinkStorage::new().with_arena(|arena| {
        arena.alloc(8).fill(1);
        let mut empty = arena.image(0);
        let later = arena.alloc(32);
        later.fill(3);
        assert!(!empty.grow(32));
        assert!(empty.finish(0).is_empty());
        assert_eq!(later, &[3; 32]);
        let mut another = arena.image(0);
        assert!(another.grow(13));
        assert_eq!(another.bytes(), &[0; 13]);
    });
}

#[test]
fn an_empty_result_releases_the_complete_dirty_prefix() {
    LinkStorage::new().with_arena(|arena| {
        let mut buffer = arena.image(31);
        buffer.bytes().fill(0x55);
        assert!(buffer.grow(128));
        let start = buffer.bytes().as_ptr();
        assert!(buffer.finish(0).is_empty());
        let replacement = arena.alloc(128);
        assert_eq!(replacement.as_ptr(), start);
        assert_eq!(replacement, &[0; 128]);
    });
}
