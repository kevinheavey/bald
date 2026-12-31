// Same driver for the real release library and both builds of its selected module.
use mem_owner::reservation::{ARENA_ALIGNMENT as A, Reservation};
use std::hint::black_box;

const PAGE: usize = 4096;
const ODD: usize = PAGE * 5 + 77;

fn transfer(owner: Reservation) {
    assert_eq!(owner.size(), ODD);
    let p = owner.address();
    // SAFETY: this is an exclusive, live read/write mapping of ODD bytes.
    unsafe {
        let data = std::slice::from_raw_parts_mut(p, ODD);
        assert_eq!((data[0], data[ODD - 1]), (0, 0));
        data[0] = 41;
        data[ODD - 1] = 252;
    }
    let raw = owner.into_raw();
    assert_eq!(p.addr(), raw.addr());
    // SAFETY: into_raw relinquished exactly this range. The reference above ended.
    let restored = unsafe { Reservation::from_raw(raw, ODD) };
    let p = black_box(restored.address());
    // SAFETY: the restored owner keeps the whole range mapped and readable.
    let data = unsafe { std::slice::from_raw_parts(p, ODD) };
    assert_eq!((data[0], data[ODD - 1]), (41, 252));
}

fn trim(offset: usize) {
    // Exercise every page-aligned start, independent of the kernel's
    // preferred alignment. Partition one fresh mapping into disjoint owners.
    let raw = Reservation::anonymous_noreserve(4 * A).unwrap().into_raw();
    let prefix = (A + offset - raw.addr() % A) % A;
    let p = raw.wrapping_add(prefix);
    assert_eq!(p.addr() % A, offset);
    let start = p.wrapping_add((A - offset) % A);
    // SAFETY: all boundaries are page-aligned and in [raw, raw+4*A].
    // Retain the middle 2*A bytes and release the other two parts.
    let mut middle = unsafe {
        if prefix != 0 {
            drop(Reservation::from_raw(raw, prefix));
        }
        drop(Reservation::from_raw(p.wrapping_add(2 * A), 2 * A - prefix));
        Reservation::from_raw(p, 2 * A)
    };
    let first = (offset / PAGE) as u8;
    // SAFETY: [start, start+A) lies inside the writable middle piece.
    unsafe {
        let data = std::slice::from_raw_parts_mut(start, A);
        assert_eq!((data[0], data[A - 1]), (0, 0));
        data[0] = first;
        data[A - 1] = !first;
    }
    middle = black_box(middle).trim_for_arena().unwrap();
    let retained = black_box(middle.address());
    assert_eq!(retained.addr(), start.addr());
    assert_eq!(retained.addr() % A, 0);
    assert_eq!(middle.size(), A);
    // SAFETY: middle owns the retained range. No mutable reference is live.
    let bytes = unsafe { std::slice::from_raw_parts(retained, A) };
    assert_eq!((bytes[0], bytes[A - 1]), (first, !first));
}

fn main() {
    assert_eq!(A, 2 << 20);
    if let Some(n) = std::env::args().nth(1) {
        let rounds = n.parse::<usize>().unwrap();
        for _ in 0..rounds {
            let owner = Reservation::anonymous_noreserve(2 * A).unwrap().trim_for_arena().unwrap();
            assert_eq!(owner.size(), A);
            assert_eq!(owner.address().addr() % A, 0);
            drop(black_box(owner));
        }
        println!("{rounds}");
        return;
    }
    // Two deliberately invalid calls delimit exactly the observed operations.
    assert!(Reservation::anonymous(0).is_none());
    let owner = Reservation::anonymous(ODD);
    let failed = owner.is_none();
    if let Some(mapped) = owner {
        transfer(mapped);
    }
    assert!(Reservation::anonymous_noreserve(usize::MAX).is_none());
    let guarded = Reservation::inaccessible(7 * PAGE + 99).unwrap();
    assert_eq!(guarded.size(), 7 * PAGE + 99);
    assert_eq!(guarded.address().addr() % PAGE, 0);
    drop(guarded);
    for size in [PAGE, A, A + PAGE] {
        assert!(Reservation::anonymous_noreserve(size).unwrap().trim_for_arena().is_none());
    }
    for k in 0..A / PAGE {
        trim(k * PAGE);
    }
    assert!(Reservation::anonymous(0).is_none());
    println!("{} {failed}", A / PAGE);
}
