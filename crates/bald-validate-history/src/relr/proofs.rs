use super::{admit, checked_tail};

#[cfg(kani)]
#[kani::proof]
fn slot_suffix_is_exact() {
    let (vaddr, offset, filesz, addr, file, size, probe): (u64, u64, u64, u64, u64, u64, u64) = kani::any();
    let load = super::Segment { kind: 1, flags: 4, vaddr, offset, filesz, memsz: filesz, align: 4096 };
    let range = super::tail(&load, addr, file, size);
    let start = u128::from(file) + u128::from(size);
    let end = u128::from(offset) + u128::from(filesz);
    let valid = u128::from(vaddr) + u128::from(file) == u128::from(offset) + u128::from(addr)
        && file >= offset
        && u128::from(file) < end
        && start <= end
        && end <= usize::MAX as u128;
    assert_eq!(range.is_some(), valid);
    if let Some(range) = range {
        assert_eq!(range.contains(&(probe as usize)), (start..end).contains(&u128::from(probe)));
        kani::cover!(size == 0 && file == probe && file > u32::MAX as u64, "entire slot retired above 4 GiB");
        kani::cover!(range.is_empty(), "slot exactly full");
    }
    kani::cover!(start > u128::from(u64::MAX) && end <= u128::from(u64::MAX), "active extent overflow");
}

// Induction on verified images, quantified over one arbitrary offset.
// The ghost value is zero on allocation or reset, otherwise the most
// recently validated active byte at this offset. The rest of the tail
// contributes independent equality/zero facts. No edit count is bounded.
#[cfg(kani)]
#[kani::proof]
fn every_inactive_byte_has_a_verified_origin() {
    let (active, capacity, at): (u64, u64, u64) = kani::any();
    kani::assume(active <= at && at < capacity);
    let (value, last_write): (u8, u8) = kani::any();
    let (same_slot, rest_equal, rest_zero): (bool, bool, bool) = kani::any();
    let previous_active: u64 = kani::any();
    kani::assume(previous_active <= capacity);
    // If previously active, last_write comes from the just-validated
    // relocation. If inactive, it comes from the induction hypothesis.
    let inherited = same_slot && rest_equal && last_write == value;
    let zero = rest_zero && value == 0;
    let ok = admit(active, capacity - active, inherited, zero);
    let fresh = active > 0 && 2 * u128::from(active) + 65536 == u128::from(capacity) && zero;
    assert_eq!(ok, fresh || inherited);
    if ok {
        if fresh || !same_slot {
            assert!(value == 0);
        } else {
            assert!(value == last_write);
        }
    }
    kani::cover!(ok && !same_slot, "initial allocation");
    kani::cover!(ok && same_slot && value != last_write, "full reset clears a retired byte");
    kani::cover!(ok && active == 0 && at < previous_active && value != 0, "last word retired");
    kani::cover!(ok && previous_active < active && value != 0, "inactive through regrowth");
    kani::cover!(!ok && same_slot && value != last_write && rest_equal, "single changed byte");
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn a_symbolic_word_checks_every_spare_byte() {
    let (now, old): ([u8; 8], [u8; 8]) = kani::any();
    let (start, at): (usize, usize) = kani::any();
    kani::assume(start <= at && at < 8);
    let prior = kani::any::<bool>().then_some(&old[start..]);
    let ok = checked_tail(start as u64, &now[start..], prior);
    let mut equal = prior.is_some();
    for i in 0..8 {
        if i >= start && now[i] != old[i] {
            equal = false;
        }
    }
    assert_eq!(ok, equal);
    assert!(!ok || now[at] == old[at]);
    kani::cover!(ok && start == 0 && now[7] != 0, "retired full word");
    kani::cover!(!ok && prior.is_some() && start == 7, "changed last byte");
}

#[test]
fn reset_requires_the_whole_fresh_reserve() {
    let mut tail = vec![0; 65536 + 8];
    let mut old = tail.clone();
    old[0] = 9;
    old[1] = 8;
    assert!(checked_tail(8, &tail, None));
    assert!(checked_tail(8, &tail, Some(&old)));
    assert!(!checked_tail(0, &tail, None));
    assert!(!checked_tail(16, &tail, Some(&old)));
    tail[1] = 8;
    assert!(!checked_tail(8, &tail, Some(&old)));
    tail[0] = 9;
    assert!(checked_tail(0, &tail, Some(&old)));
    assert!(!checked_tail(8, &tail, None));
    assert!(!admit(u64::MAX, 65535, false, true));
}
