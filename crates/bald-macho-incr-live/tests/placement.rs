#![cfg(kani)]
#![allow(dead_code, reason = "exercise private placement helpers")]
mod match_atoms {
    include!("../src/match_atoms.rs");
}
mod placement {
    include!("../src/placement.rs");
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

    #[kani::proof]
    fn only_an_unoccupied_tail_can_consume_reserve() {
        let mut a = old();
        let (base, allocated, cursor, need, neighbor): (u64, u64, u64, u64, u64) = kani::any();
        kani::assume(a.addr >= base && need > a.slot);
        let previous = a.slot;
        let mut next = cursor;
        let end = u128::from(a.addr) + u128::from(need);
        let boundary = u128::from(a.addr) + u128::from(previous);
        let tail = boundary == u128::from(base) + u128::from(cursor);
        let fits = end <= u128::from(u64::MAX) && end <= u128::from(base) + u128::from(allocated);
        extend_tail(&mut a, &mut next, base, allocated, || need, |at| neighbor >= at);
        let grow = tail && fits && u128::from(neighbor) < boundary;
        if grow {
            assert_eq!((a.slot, next), (need, (end - u128::from(base)) as u64));
        } else {
            assert_eq!((a.slot, next), (previous, cursor));
        }
        kani::cover!(grow && next == allocated, "consumes final byte");
        kani::cover!(tail && fits && boundary == u128::from(neighbor), "zero-size alias blocks extension");
    }

    #[kani::proof]
    #[kani::unwind(4)]
    fn fallback_matches_first_free_compatible_literal() {
        let flags: u32 = kani::any();
        let atom = MachoSection {
            segname: Default::default(),
            sectname: Default::default(),
            addr: 0,
            size: 1,
            offset: 0,
            align_pow2: 2,
            alignment_offset: kani::any(),
            flags,
            input_section: bald_macho_ids::InputSectionId::from_u32(0),
            relocs: vec![],
            reloc_values: vec![],
            rewritten: None,
        };
        let old = [old(), old()];
        kani::assume(old[0].addr != old[1].addr);
        let taken: [bool; 2] = kani::any();
        let previous: [Option<u8>; 2] = kani::any();
        let new: u8 = kani::any();
        let read = |addr, size| {
            assert_eq!(size, 1);
            previous[usize::from(addr == old[1].addr)].map(|b| vec![b])
        };
        let got = crate::match_atoms::fallback(&atom, 0, &[0, 1], &old, &taken, &read, || std::slice::from_ref(&new));
        let literal = matches!(flags & 255, 2 | 3 | 4 | 14);
        let bias = if flags & 255 == 2 || flags & 0x80000000 != 0 { 0 } else { atom.alignment_offset };
        let fits = |i: usize| {
            !taken[i]
                && old[i].out_sec == 0
                && old[i].slot > 0
                && old[i].addr % 4 == bias % 4
                && (!literal || previous[i] == Some(new))
        };
        assert_eq!(got, (0..2).find(|&i| fits(i)));
        kani::cover!(literal && got == Some(1) && previous[0] != Some(new), "a second literal matches");
    }
}
