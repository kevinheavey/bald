#![cfg(kani)]

use bald_macho_incr_slots_state::objc_slots::{ObjcSlot, Slots, Users};

fn check_table<const WIDTH: u64>() {
    let base: u64 = kani::any();
    kani::assume(base <= u64::MAX - WIDTH);
    let stubs = [base, base + WIDTH];
    let slots = stubs.map(|stub| ObjcSlot {
        stub,
        selref: kani::any(),
        string: kani::any(),
        span: kani::any(),
        users: Users { live: kani::any(), strong: kani::any() },
    });
    let mut table = Slots::ordered(WIDTH.try_into().unwrap(), slots.into_iter());
    let address: u64 = kani::any();
    assert_eq!(table.get(address).map(|s| s.stub), stubs.into_iter().find(|&s| s == address));
    let refs: [bool; 2] = kani::any();
    let second = u32::from(refs[0]) + u32::from(refs[1]);
    let increments = [2 - second, second];
    for i in 0..2 {
        let old = slots[i].users;
        kani::assume(old.live.max(old.strong) <= u32::MAX - increments[i]);
    }
    table.count(refs.into_iter().map(|second| stubs[usize::from(second)])).unwrap();
    for i in 0..2 {
        let old = slots[i];
        let current = table.get(old.stub).unwrap();
        assert_eq!((current.selref, current.string, current.span), (old.selref, old.string, old.span));
        let expected = Users { live: old.users.live + increments[i], strong: old.users.strong + increments[i] };
        assert_eq!(current.users, expected);
        assert_eq!(Users::unpack(current.users.packed()), expected);
    }
    kani::cover!(base < address && address < stubs[1], "interior byte is not a stub");
    kani::cover!(second == 2 && slots[1].users.strong == u32::MAX - 2, "repeated references reach the limit");
}

// Use the actual stub widths from bald-macho-incr-refs.
#[kani::proof]
#[kani::unwind(4)]
fn x86_64_selector_lookup_and_counts() {
    check_table::<13>();
}

#[kani::proof]
#[kani::unwind(4)]
fn arm64_selector_lookup_and_counts() {
    check_table::<32>();
}
