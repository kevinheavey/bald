use super::Cursor;

#[kani::proof]
fn only_representable_segments_can_be_opened() {
    let (base, used, capacity): (u64, u64, u64) = kani::any();
    let end = u128::from(base) + u128::from(capacity);
    let cursor = Cursor::new(base, used, capacity);
    assert_eq!(cursor.is_ok(), used <= capacity && end <= u128::from(u64::MAX));
    if let Ok(cursor) = cursor {
        assert_eq!(u128::from(cursor.next()), u128::from(base) + u128::from(used));
        assert_eq!(u128::from(cursor.end()), end);
    }
}

// Only diagnostic rendering is stubbed. The refusal and cursor update run as in the linker.
#[allow(dead_code, reason = "called through kani::stub")]
fn diagnostic(_: &Cursor, _: u64, _: u64) -> String {
    String::new()
}

fn check_result(before: Cursor, after: Cursor, size: u64, first: u128, result: Result<u64, String>) {
    let end = first + u128::from(size);
    assert_eq!(result.is_ok(), end <= u128::from(before.end()));
    match result {
        Ok(at) => {
            assert_eq!(u128::from(at), first);
            assert!(at >= before.next());
            assert_eq!(u128::from(after.next()), end);
        }
        Err(_) => assert_eq!(after.next(), before.next()),
    }
    assert_eq!(after.end(), before.end());
}

fn check_take(next: u64, end: u64, size: u64, align: u64, first: u128) {
    kani::assume(next <= end);
    let mut cursor = Cursor { next, end };
    let before = cursor;
    let result = cursor.take(size, align);
    check_result(before, cursor, size, first, result);
}

#[kani::proof]
#[kani::stub(Cursor::full, diagnostic)]
fn power_of_two_and_zero_alignments_take_exactly_what_fits() {
    let (next, end, size): (u64, u64, u64) = kani::any();
    let align = if kani::any() { 0 } else { 1u64 << (kani::any::<u8>() % 64) };
    let mask = u128::from(align.max(1) - 1);
    check_take(next, end, size, align, (u128::from(next) + mask) & !mask);
}

#[kani::proof]
#[kani::stub(Cursor::full, diagnostic)]
fn reservation_commits_exactly_the_aligned_ranges_that_fit() {
    let (next, end, size, aligned): (u64, u64, u64, Option<u64>) = kani::any();
    kani::assume(next <= end && aligned.is_none_or(|at| next <= at));
    let mut cursor = Cursor { next, end };
    let before = cursor;
    let result = cursor.take_aligned(aligned, size);
    check_result(before, cursor, size, aligned.map_or(1u128 << 64, u128::from), result);
}

#[kani::proof]
#[kani::stub(Cursor::full, diagnostic)]
fn small_alignments_match_widened_division() {
    let (next, align): (u8, u8) = kani::any();
    let (next, align) = (u64::from(next), u64::from(align));
    let divisor = u128::from(align.max(1));
    check_take(next, kani::any(), kani::any(), align, u128::from(next).div_ceil(divisor) * divisor);
}

#[kani::proof]
fn general_alignment_finds_the_block_after_the_preceding_byte() {
    let (previous, align, remainder): (u64, u64, u64) = kani::any();
    // previous % align has both bounds for every nonzero divisor.
    kani::assume(remainder <= previous && remainder < align);
    let padding = u128::from(align - 1) - u128::from(remainder);
    let first = u128::from(previous) + 1 + padding;
    let aligned = super::next_block(previous, align, remainder);
    assert_eq!(aligned.map(u128::from), (first <= u128::from(u64::MAX)).then_some(first));
}

#[kani::proof]
#[kani::stub(Cursor::full, diagnostic)]
fn aligned_tail_preserves_the_used_prefix() {
    let (next, end, size): (u64, u64, u64) = kani::any();
    kani::assume(next <= end);
    let align = 1u64 << (kani::any::<u8>() % 64);
    let mut cursor = Cursor { next, end };
    let result = cursor.take_tail(size, align);
    let mask = u128::from(align - 1);
    let first = (u128::from(next) + mask) & !mask;
    assert_eq!(result.is_ok(), first + u128::from(size) <= u128::from(end));
    assert_eq!(cursor.next(), next);
    if let Ok(at) = result {
        assert_eq!(cursor.end(), at);
        assert!(at >= next && at & (align - 1) == 0);
        let limit = u128::from(at) + u128::from(size);
        assert!(limit <= u128::from(end) && limit + u128::from(align) > u128::from(end));
    } else {
        assert_eq!(cursor.end(), end);
    }
}
