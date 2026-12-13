use super::{FreeGap, Gaps, OutputState, Pinned, SectionState};

fn gap(capacity: u64) -> SectionState {
    SectionState { key: b"\0cold\0".to_vec(), out: 0, off: 0, len: capacity, capacity }
}

#[kani::proof]
#[kani::unwind(8)]
fn a_pin_excludes_exactly_its_half_open_gap() {
    let (rva, capacity, pin): (u64, u64, u64) = kani::any();
    kani::assume(rva <= u64::MAX - capacity);
    let output = OutputState {
        name: vec![],
        chars: 0,
        rva,
        file_off: 0,
        size: capacity,
        raw: capacity,
        reserve: (capacity, capacity),
        cursor: capacity,
    };
    let pinned = Pinned { key: 1, rva: pin, thunk_room: 16 };
    let outputs = [output];
    let eligible = FreeGap::eligible(&gap(capacity), &[pinned], None, &outputs);
    assert_eq!(eligible, FreeGap::eligible(&gap(capacity), &[], Some(&[pin]), &outputs));
    let blocked = pin.checked_sub(rva).is_some_and(|offset| offset < capacity);
    assert_eq!(eligible, !blocked);
    kani::cover!(capacity > 0 && pin == rva + capacity, "a pin just beyond the gap permits reuse");
}

// The allocator only copies split keys. Preserve their address identity
// without pulling integer-to-hex formatting into the arithmetic proof.
#[allow(dead_code, reason = "called through kani::stub")]
fn key_bytes(rva: u64) -> Vec<u8> {
    rva.to_le_bytes().to_vec()
}

#[kani::proof]
#[kani::stub(super::key, key_bytes)]
#[kani::unwind(3)]
fn aligned_allocation_accounts_for_padding_growth_and_remainder() {
    let (rva, len): (u64, u64) = kani::any();
    let size = u64::from(kani::any::<u32>());
    let shift: u8 = kani::any();
    kani::assume(shift <= 13 && size != 0 && rva <= u64::MAX - len);
    let align = 1u64 << shift;
    kani::assume(rva <= u64::MAX - (align - 1));
    let allow: bool = kani::any();
    let padding = rva.wrapping_neg() & (align - 1);
    // Exercise the production short-list queue directly. This one-gap
    // fixture cannot cross the threshold for the tree-backed queue.
    let mut gaps = vec![FreeGap(gap(len))];
    let mut split = Vec::new();
    let result = Gaps::take_from(&mut gaps, &mut split, (0, rva), align, size, |start, capacity| {
        assert_eq!(start, rva + padding);
        assert_eq!(capacity, len - padding);
        allow
    });
    assert_eq!(result.is_some(), allow && u128::from(padding) + u128::from(size) <= u128::from(len));
    if let Some((off, capacity, _)) = result {
        assert_eq!(off, padding);
        let room = len - off;
        let extra = if size < 256 { 0 } else { (size >> 2).min(room - size) };
        assert_eq!(capacity, size + extra);
        let left = room - capacity;
        assert_eq!(gaps.len(), usize::from(left != 0));
        let mut rest = split.into_iter();
        if left != 0 {
            let next = rest.next().unwrap();
            assert_eq!((gaps[0].0.off, gaps[0].0.capacity), (next.off, left));
            assert_eq!((next.out, next.off, next.len, next.capacity), (0, off + capacity, left, left));
        }
        assert!(rest.next().is_none());
        kani::cover!(padding != 0 && extra != 0 && left != 0, "alignment and slack leave a second usable gap");
        kani::cover!(padding == 0 && size == 256 && left == 0, "growth threshold with no remainder");
    } else {
        assert!(split.is_empty());
        assert_eq!(gaps.len(), 1);
        assert_eq!((gaps[0].0.off, gaps[0].0.capacity), (0, len));
        kani::cover!(!allow && padding == 0 && size == len, "placement vetoes an exact fit");
        kani::cover!(allow && padding != 0 && size == len, "alignment alone prevents a fit");
    }
}
