//! Run with the existing reservation driver against the whole library.
unsafe fn preserved(owner: &Reservation) {
    assert_eq!(owner.size(), 3 * A);
    // SAFETY: the caller passes the exclusive read/write mapping from hints().
    // Hints leave it readable until its owner is dropped.
    let bytes = unsafe { std::slice::from_raw_parts(owner.address(), owner.size()) };
    assert_eq!((bytes[0], bytes[A], bytes[3 * A - 1]), (31, 113, 199));
}

fn hints() {
    use bald_memory_advice::huge::Pages;
    // Two invalid sizes separate application operations from runtime startup.
    assert!(Reservation::anonymous(0).is_none());
    let owner = Reservation::anonymous_noreserve(4 * A).unwrap().trim_for_arena().unwrap();
    let base = owner.address();
    assert_eq!(owner.size(), 3 * A);
    assert_eq!(base.addr() % A, 0);
    {
        // SAFETY: these offsets belong to this new, exclusive writable owner.
        let bytes = unsafe { std::slice::from_raw_parts_mut(base, 3 * A) };
        bytes[0] = 31;
        bytes[A] = 113;
        bytes[3 * A - 1] = 199;
    }
    let all = owner.pages();
    let tail = all.after_first_huge_page().unwrap();
    let last = tail.after_first_huge_page().unwrap();
    assert!(last.after_first_huge_page().is_none());
    // SAFETY: the live subrange starts at a page boundary and ends at
    // the region's original end. The owner outlives the page-policy call.
    let odd = unsafe { Pages::from_raw(base.wrapping_add(PAGE).cast(), 3 * A - PAGE) };
    assert!(odd.after_first_huge_page().is_none());
    let a = all.prefer_huge();
    // SAFETY: each call borrows this same live, readable mapping.
    unsafe { preserved(&owner) };
    let b = tail.prefer_small();
    unsafe { preserved(&owner) };
    let c = last.prefer_huge();
    unsafe { preserved(&owner) };
    drop(owner);
    let hidden = Reservation::inaccessible(5 * PAGE).unwrap();
    let d = hidden.pages().prefer_small();
    drop(hidden);
    assert!(Reservation::anonymous(0).is_none());
    println!("{a} {b} {c} {d}");
}

fn main() {
    if std::env::args().nth(1).is_some() {
        hints();
    } else {
        ownership();
    }
}
