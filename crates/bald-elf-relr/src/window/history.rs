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
