#![cfg(kani)]

use bald_elf_replace_copies::entry::Pinned;

fn pin() -> Pinned {
    Pinned {
        address: kani::any(),
        room: kani::any(),
        function: true,
        size: kani::any(),
        weak: kani::any(),
        visibility: Some(0),
        shared: kani::any(),
    }
}

#[kani::proof]
fn changing_a_public_entry_reports_its_old_address() {
    let previous = kani::any::<bool>().then(pin);
    let alias = kani::any::<bool>().then(pin);
    let relocates = kani::any();
    let body = kani::any();
    let entry = Pinned::publish(previous.as_ref(), || alias.as_ref(), relocates, false, body);
    match previous {
        Some(old) if relocates => {
            assert_eq!((entry.address, entry.room), body);
            assert_eq!(entry.retired, Some((old.address, if old.shared { 0 } else { old.room })));
            assert!(!entry.shared);
            kani::cover!(entry.address != old.address, "changed public address reported");
        }
        Some(old) => {
            assert_eq!((entry.address, entry.room, entry.shared), (old.address, old.room, old.shared));
            assert!(entry.retired.is_none());
        }
        None => {
            let expected = alias.filter(|_| !relocates).map_or(body, |p| (p.address, p.room));
            assert_eq!((entry.address, entry.room), expected);
            assert!(entry.retired.is_none());
        }
    }
}
