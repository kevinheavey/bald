//! Project a history onto one arbitrary even address. Each iteration
//! begins an edit, routes another record, or attempts to publish. A
//! missing mapping poisons the whole attempt, even for a different site.
//! The encoded size is an input here. Encoding and the actual bytes in
//! the write queue are checked separately.
use super::{Area, Rela, Route, retained, route};

#[kani::proof]
fn edit_history_preserves_the_watched_addend() {
    let (query, bias, capacity, n): (u64, u64, u64, usize) = kani::any();
    kani::assume(query & 1 == 0);
    let kind: u32 = kani::any();
    let area = Area::new(0, 0, 0, capacity).unwrap();
    // CBMC 6.11 can havoc a loop-carried bool to a noncanonical
    // byte. Use numeric flags with explicit domains in the invariant.
    let mut live = u8::from(kani::any::<bool>());
    let mut value: u64 = kani::any();
    let mut staged = 0u8;
    let mut addend = 0u64;
    let mut valid = 1u8;
    let mut open = 0u8;
    let mut i = 0usize;

    // Independent specification in loader values, including load bias.
    let mut published = live;
    let mut loaded = value.wrapping_add(bias);
    let mut pending = 0u8;
    let mut next = bias;
    let mut failed = 0u8;
    #[kani::loop_invariant(i <= n && open <= 1 && live <= 1 && staged <= 1
        && valid <= 1 && failed <= 1 && live == published && (value as u128 + bias as u128) as u64 == loaded
        && valid != failed && staged == pending && (addend as u128 + bias as u128) as u64 == next)]
    while i < n {
        if open == 0 {
            let removed: bool = kani::any();
            staged = u8::from(live == 1 && retained(query, &|_| removed).is_some());
            addend = value;
            valid = 1;
            pending = u8::from(published == 1 && !removed);
            next = loaded;
            failed = 0;
            open = 1;
        } else if kani::any() {
            let record = Rela { offset: kani::any(), kind: kani::any(), sym: kani::any(), addend: kani::any() };
            let mapped: bool = kani::any();
            match route(&record, kind, &|_| mapped.then_some(0)) {
                Some(Route::Packed { record, .. }) if record.offset == query => {
                    staged = 1;
                    addend = record.addend as u64;
                }
                None => valid = 0,
                _ => {}
            }
            if record.sym == 0 && record.kind == kind && record.offset.is_multiple_of(2) {
                failed |= u8::from(!mapped);
                if record.offset == query && mapped {
                    pending = 1;
                    next = bias.wrapping_add_signed(record.addend);
                }
            }
        } else {
            let bytes: u64 = kani::any();
            if valid == 1 && area.with_used(bytes).is_some() {
                live = staged;
                value = addend;
            }
            if failed == 0 && bytes <= capacity {
                published = pending;
                loaded = next;
            }
            open = 0;
        }
        i += 1;
    }
    assert!(i == n && live == published);
    assert!(live == 0 || value.wrapping_add(bias) == loaded);
    kani::cover!(n > 65535 && open == 0 && live == 1, "long published history");
    kani::cover!(open == 1 && live == 1 && staged == 0, "uncommitted removal");
    kani::cover!(open == 0 && failed == 1 && live == 1 && addend != value, "failed update keeps old value");
    kani::cover!(open == 0 && live == 0 && staged == 1 && valid == 1, "table did not fit");
}
