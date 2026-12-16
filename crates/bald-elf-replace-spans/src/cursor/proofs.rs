use super::Cursor;
use std::cell::Cell;
use std::num::NonZeroU64;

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

// Cursor::take stubs only diagnostic rendering. The refusal and cursor update run as in the linker.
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

// Model the primitive remainder by its two bounds. The small-input proof
// above runs the real division. LinkAllocation.aligned_exact proves the
// full-width formula against the MIR projection, including block_offset.
thread_local! {
    static DIVISION: Cell<Option<(u64, NonZeroU64, u64)>> = const { Cell::new(None) };
}

#[allow(dead_code, reason = "called through kani::stub")]
fn modeled_offset(address: u64, align: NonZeroU64) -> u64 {
    let (previous, divisor, remainder) = DIVISION.take().unwrap();
    assert_eq!((address, align), (previous, divisor));
    remainder
}

#[kani::proof]
#[kani::stub(crate::block_offset, modeled_offset)]
fn general_alignment_finds_the_block_after_the_preceding_byte() {
    let (previous, align, remainder): (u64, u64, u64) = kani::any();
    kani::assume(remainder <= previous && remainder < align);
    let divisor = NonZeroU64::new(align).unwrap();
    DIVISION.set(Some((previous, divisor, remainder)));
    let padding = u128::from(align - 1) - u128::from(remainder);
    let first = u128::from(previous) + 1 + padding;
    let aligned = super::next_block(previous, divisor);
    assert!(DIVISION.get().is_none());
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

// Input to the planner after laying out the template. The previous
// patch determines the available end. A missing RELRO has both cursors zero.
#[kani::proof]
#[kani::stub(Cursor::full, diagnostic)]
fn template_leaves_the_ordinary_prefix_available_for_the_next_patch() {
    let (next, end, initialized, append): (u64, u64, u64, u64) = kani::any();
    kani::assume(next <= end && end != 0);
    let align = 1u64 << (kani::any::<u8>() & 63);
    let protected: bool = kani::any();
    let before = Cursor { next, end };
    let empty = Cursor { next: 0, end: 0 };
    // A protected segment and an ordinary data prefix may coexist.
    let (n, e): (u64, u64) = kani::any();
    kani::assume(n <= e);
    let alternate = if protected { Cursor { next: n, end: e } } else { empty };
    let (mut relro, mut data) = if protected { (before, alternate) } else { (empty, before) };
    let result = Cursor::reserve_template(&mut relro, &mut data, initialized, align);
    let (mut used, other) = if protected { (relro, data) } else { (data, relro) };
    assert!(other.next == alternate.next && other.end == alternate.end);
    assert!(used.next == next);
    let bytes = u128::from(initialized.max(1));
    let step = u128::from(align.max(8));
    let mask = step - 1;
    let first = (u128::from(next) + mask) & !mask;
    assert!(result.is_ok() == (first + bytes <= u128::from(end)));
    let Ok(start) = result else {
        assert!(used.end == end);
        kani::cover!(end == next && initialized == 0, "even an empty template needs a byte");
        return;
    };
    assert!(start >= next && used.end == start && start & 7 == 0 && start & (align - 1) == 0);
    let limit = u128::from(start) + bytes;
    assert!(limit <= u128::from(end) && limit + step > u128::from(end));
    let ordinary = used.take(append, 8);
    let at = (u128::from(next) + 7) & !7;
    assert!(ordinary.is_ok() == (at + u128::from(append) <= u128::from(start)));
    if let Ok(p) = ordinary {
        assert!(u128::from(p) == at && used.next == p + append && used.next <= start);
    } else {
        assert!(used.next == next);
    }
    assert!(used.end == start);
    kani::cover!(protected && alternate.end > alternate.next, "RELRO takes priority over available data");
    kani::cover!(protected && append > 0 && ordinary.is_ok() && used.next == start, "GOT reaches the template exactly");
    kani::cover!(
        !protected && align > 8 && initialized > 0 && ordinary.is_ok(),
        "data segment with strong TLS alignment"
    );
    kani::cover!(!protected && initialized == 0 && end - start == 1, "zero-only TLS keeps its own byte");
    kani::cover!(ordinary.is_err() && at + u128::from(append) <= u128::from(end), "new allocation would enter TLS");
}
