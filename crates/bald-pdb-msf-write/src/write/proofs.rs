#[kani::proof]
#[kani::unwind(4)]
fn runs_agree_with_scalar_pages() {
    let start: u32 = kani::any();
    let count = 3;
    let (mut next, mut scalar) = (start, start);
    let mut expected = Vec::with_capacity(count as usize);
    let small = super::allocate_small(&mut scalar, count, &mut expected, |x| x & 511);
    let mut used = 0;
    let runs = super::for_runs(&mut next, count, 512, |run| {
        assert!(!run.is_empty());
        for page in run {
            assert_eq!(page, expected[used]);
            assert!(!matches!(page % 512, 1 | 2));
            used += 1;
        }
    });
    assert_eq!(runs.is_some(), small.is_some());
    assert_eq!(next, scalar);
    if runs.is_some() {
        assert_eq!(used, count as usize);
    }
    kani::cover!(start % 512 == 511, "run straddles free maps");
    kani::cover!(small.is_none(), "cursor overflow");
}

#[kani::proof]
#[kani::unwind(5)]
fn format_is_first_with_enough_usable_pages() {
    let sizes: [u32; 4] = kani::any();
    let streams = sizes.map(|x| x as usize);
    let result = super::select_format(&streams).ok();
    let mut expected = None;
    // Count available slots from the file limit down, independently of
    // the writer's formula for the number of intervening map pairs.
    for (b, mult) in [(4096u64, 1u64), (8192, 2), (16384, 3), (32768, 4)] {
        let mut data = 0;
        for x in sizes {
            data += (u64::from(x) + b - 1) / b;
        }
        let dir = (20 + 4 * data + b - 1) / b;
        let pages = u64::from(u32::MAX) * mult / b;
        let pairs = (pages - 2) / b;
        let usable = pages - 4 - 2 * pairs;
        if !sizes.contains(&u32::MAX) && dir <= b / 4 && data + dir <= usable {
            expected = Some(b as usize);
            break;
        }
    }
    assert_eq!(result, expected);
    kani::cover!(result == Some(8192), "first format too small");
    kani::cover!(result.is_none() && !sizes.contains(&u32::MAX), "all formats too small");
}

// Four-byte blocks let two map intervals fit in a 28-byte fixture.
#[kani::proof]
#[kani::unwind(5)]
fn free_maps_clear_exactly_allocated_bits() {
    let mut bytes: [u8; 28] = kani::any();
    let count = kani::any_where(|&x: &usize| x <= 64);
    let probe = kani::any_where(|&x: &usize| x < 28);
    let before = bytes[probe];
    super::mark_pages_used(&mut bytes, count, 4);
    let slot = probe / 4;
    let first = (slot / 4) * 32 + (probe % 4) * 8;
    let used = if matches!(slot % 4, 1 | 2) { count.saturating_sub(first).min(8) } else { 0 };
    assert_eq!(bytes[probe], before & ((255u16 << used) as u8));
    kani::cover!(count == 33 && slot == 6, "second map interval partial byte");
}
