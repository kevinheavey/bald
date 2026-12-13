//! Induction over sorted, even, target-width input. Each emitted word
//! closes a strictly ordered prefix. Within a window its unsent suffix
//! consists of exactly the slots in the pending bitmap, in slot order.
//! A watched slot ranges over the entire window. Nothing depends on how
//! many words or duplicate sites preceded the step.
use super::Window;

fn limit<const W: u64>() -> u64 {
    if W == 4 { u64::from(u32::MAX) } else { u64::MAX }
}

fn slots<const W: u64>() -> u64 {
    if W == 4 { 31 } else { 63 }
}

// The loader advances in mathematical addresses. An encoder cursor
// beyond u64::MAX is either absent after a literal or saturated after
// a bitmap. Neither can admit another even site in that run.
fn end<const W: u64>(cursor: u64) -> u128 {
    u128::from(cursor) + u128::from(slots::<W>()) * u128::from(W)
}

fn literal<const W: u64>() {
    let (a, b): (u64, u64) = kani::any();
    kani::assume(a <= b && b <= limit::<W>() && (a | b) & 1 == 0);
    // The equal-run scan can be at any prefix length, independently
    // of the number of duplicates before this candidate.
    let at: usize = kani::any();
    kani::assume(at < usize::MAX);
    let skip = super::after_duplicate(a, Some(&b), at);
    assert!(skip == (a == b).then_some(at + 1));
    assert!(super::after_duplicate(a, None, at).is_none());
    let (word, next, window) = Window::<W>::literal(&[a, b], 0);
    // Inserting another equal site before the remainder consumes one
    // more input and changes neither the emitted literal nor the cursor.
    let (again, after, repeated) = Window::<W>::literal(&[a, a, b], 0);
    assert!(word == a && again == word && word & 1 == 0);
    assert!(next == if a == b { 2 } else { 1 });
    assert!(after == next + 1);
    let cursor = u128::from(a) + u128::from(W);
    assert!(window.is_some() == (cursor <= u128::from(u64::MAX)));
    assert!(repeated.is_some() == window.is_some());
    kani::cover!(a == b && a == limit::<W>() - 1, "duplicate literal at the last even address");
    kani::cover!(b - a == 2 && a % W == 0, "distinct site below the first bitmap slot");
    if let Some(w) = window {
        let other = repeated.unwrap();
        assert!(u128::from(w.cursor) == cursor && w.bitmap == 0);
        assert!(w.end == end::<W>(w.cursor).min(u128::from(u64::MAX)) as u64);
        assert!(w.cursor == other.cursor && w.end == other.end && other.bitmap == 0);
        // The next distinct site may precede slot zero only when it
        // belongs to a different residue and must start another run.
        assert!(a == b || b >= w.cursor || b % W != w.cursor % W);
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn a_literal_starts_one_run_regardless_of_multiplicity() {
    literal::<4>();
    literal::<8>();
}

fn insert<const W: u64>() {
    let (cursor, previous, address, mask, watch): (u64, u64, u64, u64, u64) = kani::any();
    kani::assume((previous | address) & 1 == 0 && previous <= address && address <= limit::<W>());
    kani::assume(cursor & 1 == 0 || cursor == u64::MAX);
    kani::assume(watch < slots::<W>() && mask >> slots::<W>() == 0);
    let origin = u128::from(cursor);
    if mask == 0 {
        // After a literal or a flush, no consumed site is in this
        // window. A pending residue change may lie below the cursor.
        kani::assume(previous < cursor && previous < address);
        kani::assume(address >= cursor || address % W != cursor % W);
    } else {
        // The previous input is exactly the highest marked slot.
        kani::assume(previous >= cursor && previous % W == cursor % W);
        let last = (previous - cursor) / W;
        kani::assume(last < slots::<W>() && mask >> last == 1);
    }
    let mut w = Window::<W>::new(cursor);
    w.bitmap = mask;
    if mask == 0 {
        assert!(w.flush().is_none());
    }
    let at: usize = kani::any();
    kani::assume(at < usize::MAX);
    let mut index = at;
    let accepted = w.insert(address, &mut index);
    let fits = address >= cursor && u128::from(address) < end::<W>(cursor) && address % W == cursor % W;
    assert!(accepted == fits);
    assert!(index == at + usize::from(fits));
    assert!(w.cursor == cursor && w.end == end::<W>(cursor).min(u128::from(u64::MAX)) as u64);
    kani::cover!(accepted && address == previous, "repeat an existing bitmap site");
    kani::cover!(accepted && address == limit::<W>() - 1, "last even site in a partial final window");
    kani::cover!(accepted && w.bitmap == (1u64 << slots::<W>()) - 1, "fill the entire bitmap");
    kani::cover!(!accepted && address < cursor, "reset below the new cursor");
    if accepted {
        let slot = origin + u128::from(watch) * u128::from(W);
        let already = (mask >> watch) & 1 != 0;
        let marked = (w.bitmap >> watch) & 1 != 0;
        assert!(marked == (already || slot == u128::from(address)));
        assert!(!already || slot <= u128::from(previous));
        assert!((w.bitmap == mask) == (address == previous));
        assert!(w.bitmap >> ((address - cursor) / W) == 1);
    } else {
        assert!(address > previous && w.bitmap == mask);
    }
}

#[kani::proof]
fn inserting_a_sorted_site_marks_exactly_its_slot_once() {
    insert::<4>();
    insert::<8>();
}

// Every nonempty window has a last marked slot at a legal site.
// Closing it commits exactly those sites, in ascending loader order,
// even if the next loader cursor no longer fits in the address space.
fn flush<const W: u64>() {
    let (cursor, mask, top, watch): (u64, u64, u64, u64) = kani::any();
    kani::assume(cursor & 1 == 0 && top < slots::<W>() && watch < slots::<W>());
    kani::assume(mask >> top == 1);
    let site = |slot: u64| u128::from(cursor) + u128::from(slot) * u128::from(W);
    kani::assume(site(top) <= u128::from(limit::<W>()));
    let mut window = Window::<W>::new(cursor);
    window.bitmap = mask;
    let word = window.flush().unwrap();
    assert!(word > 1 && word & 1 == 1 && word <= limit::<W>());
    assert!(word >> 1 == mask);
    if (word >> (watch + 1)) & 1 != 0 {
        assert!(site(watch) <= site(top) && site(watch) % 2 == 0);
    }
    let next = site(slots::<W>());
    let expected = next.min(u128::from(u64::MAX)) as u64;
    assert!(window.cursor == expected && window.bitmap == 0);
    assert!(site(top) < u128::from(window.cursor));
    assert!(window.end == end::<W>(expected).min(u128::from(u64::MAX)) as u64);
    // At EOF there is never another entry for an emptied window.
    assert!(window.flush().is_none());
    kani::cover!(mask == (1u64 << slots::<W>()) - 1, "every slot emitted");
    kani::cover!(next > u128::from(limit::<W>()) && site(top) == u128::from(limit::<W>() - 1), "cursor past last site");

    // A pending site rejected by this nonempty window stays pending
    // through this advance. The insert lemma establishes that it is
    // strictly greater than the last marked slot.
    let address: u64 = kani::any();
    kani::assume(address & 1 == 0 && address <= limit::<W>() && u128::from(address) > site(top));
    kani::assume(u128::from(address) >= next || address % W != cursor % W);
    assert!(address >= window.cursor || address % W != window.cursor % W);
    let mut index = 0;
    let accepted = window.insert(address, &mut index);
    let a = u128::from(address);
    let fits = a >= next && a < next + u128::from(slots::<W>() * W) && address % W == cursor % W;
    assert!(accepted == fits && index == usize::from(fits));
    if !accepted {
        // No empty-window retry loop: reset to a literal on this site.
        assert!(window.flush().is_none());
    }
    kani::cover!(accepted && a == next, "first slot in the next bitmap");
    kani::cover!(!accepted && a < next, "residue change after a partial bitmap");
    kani::cover!(!accepted && a >= next && address % W == cursor % W, "gap forces another literal");
}

#[kani::proof]
fn flushing_emits_exactly_the_pending_sites_and_makes_progress() {
    flush::<4>();
    flush::<8>();
}
