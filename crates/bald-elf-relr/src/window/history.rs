//! A ghost observation of every insertion since the start of one
//! window. No bound on duplicate multiplicity is needed.
use super::{EvenAddress, Window};

fn history<const W: u64>() {
    let slots = if W == 4 { 31 } else { 63 };
    let count: usize = kani::any();
    let watch: u64 = kani::any();
    kani::assume(watch < slots);
    let mut w = Window::<W>::new(EvenAddress::literal(0));
    let mut seen = false;
    let mut i = 0usize;
    #[kani::loop_invariant(i <= count && w.cursor.0 == 0
        && w.bitmap.0 >> slots == 0
        && (w.bitmap.0 == 0) == (i == 0)
        && (w.bitmap.0 & (1u64 << watch) != 0) == seen)]
    while i < count {
        let slot: u64 = kani::any();
        kani::assume(slot < slots);
        let address = slot * W;
        seen |= slot == watch;
        let before = i;
        assert!(w.insert(address, &mut i));
        assert!(i == before + 1);
    }
    assert!(i == count);
    let entry = w.flush();
    assert!(entry.is_some() == (count > 0));
    if let Some(word) = entry {
        assert!(((word >> (watch + 1)) & 1 != 0) == seen);
    }
    assert!(w.flush().is_none());
    kani::cover!(count == usize::MAX && seen, "maximum multiplicity");
    kani::cover!(count > 63 && !seen, "long history omits the watched site");
}

#[kani::proof]
fn a_window_preserves_membership_for_any_number_of_insertions() {
    history::<4>();
    history::<8>();
}

// Compare the actual paired scan to the longest encodable prefix,
// including the first refused site and the following literal.
fn prefix<const W: u64>() {
    let (a, b): (u64, u64) = kani::any();
    kani::assume(a <= b && (a | b) & 1 == 0);
    let mut pair = [a, b];
    let mut input = super::Cursor::new(super::SortedSites::sort(&mut pair));
    let mut w = Window::<W>::new(EvenAddress::literal(0));
    let fits = |x: u64| x.is_multiple_of(W) && x / W < if W == 4 { 31 } else { 63 };
    let consumed = usize::from(fits(a)) + usize::from(fits(a) && fits(b));
    input.fill(&mut w);
    assert!(input.index == consumed);
    assert!(w.flush().is_some() == (consumed != 0));
    match input.literal::<W>() {
        Some((base, _)) => {
            assert!(consumed < 2 && base.get() == if consumed == 0 { a } else { b });
            assert!(input.index == if consumed == 0 && a != b { 1 } else { 2 });
        }
        None => assert!(consumed == 2),
    }
    kani::cover!(consumed == 0 && fits(b), "refusal cannot skip to a valid second slot");
    kani::cover!(consumed == 1, "second insertion refused");
    kani::cover!(consumed == 2 && a == b, "both accepted at the same slot");
}

#[kani::proof]
#[kani::unwind(4)]
fn paired_scan_leaves_the_first_refused_site_pending() {
    prefix::<4>();
    prefix::<8>();
}

// A whole paired iteration must agree with the two suspended scans
// used by the stream proof, even in the middle of an existing bitmap.
fn resume<const W: u64>() {
    let (at, count): (usize, usize) = kani::any();
    kani::assume(at > 0 && at <= isize::MAX as usize / 8 - 2 && count <= 2);
    let (a, b, cursor, mask): (u64, u64, u64, u64) = kani::any();
    kani::assume(a <= b && (a | b | cursor) & 1 == 0 && mask >> (W * 8 - 1) == 0);
    let get = |i: usize| {
        assert!(i >= at && i <= at + 2);
        (i - at < count).then_some(if i == at { a } else { b })
    };
    let mut window = Window::<W>::new(EvenAddress::literal(cursor));
    window.bitmap.0 = mask;
    let mut index = at;
    let mut reads = 0;
    window.fill_from(&mut index, |i| {
        assert!(i == at + reads);
        reads += 1;
        get(i)
    });
    let mut reference = crate::Encoding::<W> { cursor, mask };
    let first = count >= 1 && reference.insert(a, at);
    let second = first && count == 2 && reference.insert(b, at + 1);
    let stop = at + usize::from(first) + usize::from(second);
    assert!(index == stop && window.bitmap.0 == reference.mask);
    assert!(window.cursor.get() == cursor && reads == stop - at + 1);

    let after = Window::<W>::after_literal(EvenAddress::literal(cursor), at - 1, get);
    let same = count > 0 && a == cursor;
    assert!(after == at + usize::from(same) + usize::from(same && count == 2 && b == cursor));
    kani::cover!(count == 2 && first && !second && mask != 0, "refusal in a partial window");
    kani::cover!(at > 65535 && second && a != b, "late distinct pair");
    kani::cover!(at + 2 == isize::MAX as usize / 8 && after == at + 2, "final two duplicates");
}

#[kani::proof]
#[kani::unwind(4)]
fn paired_scan_resumes_at_any_position() {
    resume::<4>();
    resume::<8>();
}

// Isolate storage from sorting and scanning. Force a reallocation on
// the second flush. Both windows may contain any nonempty bitmap.
fn growth<const W: u64>() {
    let (base, first, second): (u64, u64, u64) = kani::any();
    let slots = W * 8 - 1;
    let limit = if W == 4 { u64::from(u32::MAX) } else { u64::MAX };
    kani::assume(base & 1 == 0 && base <= limit - W * (1 + 2 * slots));
    kani::assume(first != 0 && second != 0 && (first | second) >> slots == 0);
    let (literal, mut encoder) = crate::Encoding::<W>::literal(base);
    let mut words = Vec::with_capacity(2);
    words.push(literal);
    encoder.mask = first;
    words.push(encoder.flush().unwrap());
    assert!(words.len() == words.capacity());
    encoder.mask = second;
    words.push(encoder.flush().unwrap());
    assert!(words.len() == 3 && words.capacity() >= 3);
    assert!(words[0] == base && words[1] == (first << 1 | 1));
    assert!(words[2] == (second << 1 | 1));
    assert!(encoder.cursor == base + W * (1 + 2 * slots) && encoder.mask == 0);
    kani::cover!(words[1] == limit && words[2] == 3, "full bitmap survives growth");
    kani::cover!(words[2] == limit && base % W == 2, "full bitmap appended after growth");
}

#[kani::proof]
#[kani::unwind(3)]
fn consecutive_windows_survive_output_growth() {
    growth::<4>();
    growth::<8>();
}
