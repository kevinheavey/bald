use super::{Arena, OutputState, allocate};

#[kani::proof]
fn common_reuses_or_allocates_without_overlap() {
    let (base, cursor, end, size): (u64, u64, u64, u64) = kani::any();
    kani::assume(base > 0 && cursor <= end);
    let mut out = OutputState {
        name: Vec::new(),
        chars: 0,
        rva: base,
        file_off: 0,
        size: end,
        raw: 0,
        reserve: (0, end),
        cursor,
    };
    let alignment = 1u64 << (kani::any::<u8>() & 63);
    let arena = Arena { output: 1, offset: kani::any(), capacity: kani::any(), alignment: 1 };
    let prior = kani::any::<bool>().then_some(arena);
    let owned_end = u128::from(arena.offset) + u128::from(arena.capacity);
    let old = u128::from(base) + u128::from(arena.offset);
    let valid = prior.is_none()
        || (arena.capacity > 0
            && owned_end <= u128::from(cursor)
            && u128::from(base) + owned_end <= u128::from(u64::MAX));
    let good = size != 0 && size <= u64::from(u32::MAX) && valid;
    let reuse = prior.is_some() && size <= arena.capacity && old & u128::from(alignment - 1) == 0;
    let result = allocate(1, &mut out, prior, size, alignment);
    if let Ok(a) = result {
        assert!(good);
        assert_eq!(a.size, size);
        assert_eq!(a.rva & (alignment - 1), 0);
        if reuse {
            assert_eq!(a.arena, arena);
            assert_eq!(u128::from(a.rva), old);
            assert_eq!(out.cursor, cursor);
        } else {
            assert!(a.arena.offset >= cursor && a.arena.offset - cursor < alignment);
            assert_eq!(a.rva, base + a.arena.offset);
            assert!(a.arena.capacity >= size && a.arena.valid(&out));
            assert_eq!(out.cursor, a.arena.offset + a.arena.capacity);
        }
    } else {
        assert_eq!(out.cursor, cursor);
        if good {
            let addr = (u128::from(base) + u128::from(cursor) + u128::from(alignment - 1)) & !u128::from(alignment - 1);
            let end = u128::from(base) + u128::from(end);
            let cap = (u128::from(size) + u128::from(size / 2) + 64).min(end.saturating_sub(addr));
            assert!(!reuse && (cap < u128::from(size) || addr + cap > u128::from(u64::MAX)));
        }
    }
    kani::cover!(good && reuse, "owned arena reused");
    kani::cover!(out.cursor == end && cursor < end, "reserve exhausted exactly");
}
