#![cfg(kani)]
#![allow(dead_code, reason = "exercise the private bucket operations")]
use bald_macho_incr_state::AtomState;

mod candidates {
    include!("../src/gone.rs");
    fn old() -> AtomState {
        AtomState {
            key: kani::any(),
            addr: kani::any(),
            slot: kani::any(),
            size: 0,
            out_sec: kani::any(),
            section_attrs: 0,
            pinned: kani::any(),
            shared: kani::any(),
        }
    }

    // Project just the queried buckets. Both indexes share the same taken
    // bitmap even when a matching key is claimed before best-fit allocation.
    #[kani::proof]
    #[kani::unwind(4)]
    fn a_key_claim_then_best_fit_never_reuses_an_occupied_slot() {
        let atoms = [old(), old()];
        let rows = [atoms.to_vec()];
        let taken: [bool; 2] = kani::any();
        let mut used = [taken.to_vec()];
        let (out, key, size, second): (u32, u64, u64, u64) = kani::any();
        let fits = |addr: u64| addr & 7 == 0;
        let mut keys = Vec::with_capacity(2);
        let mut slots = Vec::with_capacity(2);
        for (i, a) in atoms.iter().enumerate() {
            if let Some((section, k)) = reusable_key(a)
                && section == out
            {
                slots.push((a.slot, 0, i));
                if k == key {
                    keys.push((0, i));
                }
            }
        }
        if slots.len() == 2 && slots[1] < slots[0] {
            slots.swap(0, 1);
        }
        let free = |i: usize| {
            let a = atoms[i];
            !a.pinned && !a.shared && !taken[i] && a.out_sec == out && a.addr % 8 == 0
        };
        let first = Gone::claim_same(&keys, size, &rows, &mut used, fits);
        assert_eq!(first, (0..2).find(|&i| free(i) && atoms[i].key == key && atoms[i].slot >= size).map(|i| (0, i)));
        let next = Gone::claim_smallest(&mut slots, second, &rows, &mut used, fits);
        let can = |i| free(i) && first != Some((0, i)) && atoms[i].slot >= second;
        let best = if can(0) && (!can(1) || atoms[0].slot <= atoms[1].slot) {
            Some((0, 0))
        } else if can(1) {
            Some((0, 1))
        } else {
            None
        };
        assert_eq!(next, best);
        for i in 0..2 {
            assert_eq!(used[0][i], taken[i] || first == Some((0, i)) || next == Some((0, i)));
        }
        kani::cover!(first.is_some() && next.is_some(), "both indexes allocate distinct slots");
        kani::cover!(can(0) && can(1) && next == Some((0, 1)), "smaller second slot wins");
    }
}
