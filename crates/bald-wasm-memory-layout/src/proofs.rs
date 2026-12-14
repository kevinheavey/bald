// Compare against arithmetic wide enough to represent both an aligned
// address just beyond u64::MAX and a full additional stack.
fn align16(n: u64) -> u128 {
    u128::from(n).div_ceil(16) * 16
}

#[kani::proof]
#[kani::unwind(40)]
fn pic_stack_ignores_data_extent_and_preserves_size() {
    let data_end = kani::any::<u64>();
    let size = kani::any::<u64>();
    let first = kani::any::<bool>();
    let pic = kani::any::<bool>();
    let result = super::Stack::place(data_end, size, first, pic);
    let bottom = if !pic && !first { align16(data_end) } else { 0 };
    let top = bottom + u128::from(size);
    let max = u128::from(u64::MAX);
    let expected_error = if bottom > max {
        Some("linear memory overflow")
    } else if size & 15 != 0 {
        Some("stack size must be 16-byte aligned")
    } else if top > max {
        Some("stack size overflow")
    } else {
        None
    };
    assert_eq!(result.as_ref().err().copied(), expected_error);
    if let Ok(stack) = result {
        if pic {
            assert!(stack.bottom == 0);
        }
        assert_eq!(u128::from(stack.bottom), bottom);
        assert_eq!(u128::from(stack.top), top);
        assert_eq!(stack.top - stack.bottom, size);
        kani::cover!(pic && !first && data_end == u64::MAX && size == 0, "PIC ignores the last data byte");
        kani::cover!(!pic && !first && data_end < stack.bottom && size > 0, "stack after an alignment gap");
        kani::cover!(!pic && first && size > 0 && data_end >= size, "ordinary stack first");
    } else {
        kani::cover!(bottom > max, "alignment overflow");
        kani::cover!(bottom <= max && size & 15 == 0 && top > max, "stack addition overflow");
        kani::cover!(!pic && size & 15 != 0, "unaligned stack size");
    }
}

// Supply the end of the reserved range, which equals data_end without
// incremental room. The symbol scan is modeled by its membership result.
#[kani::proof]
#[kani::unwind(4)]
fn heap_follows_both_ranges_and_aligns_only_when_needed() {
    let data_end = kani::any::<u64>();
    let size = kani::any::<u64>() & !15;
    let first = kani::any::<bool>();
    let pic = kani::any::<bool>();
    let referenced = kani::any::<bool>();
    let defined = kani::any::<bool>();
    let limit = kani::any::<u64>();
    let reserved = if first { kani::any::<u64>() } else { data_end };
    kani::assume(reserved >= data_end && (!first || size <= data_end));
    let Ok(stack) = super::Stack::place(data_end, size, first, pic) else { return };
    let actual = stack.heap_base(reserved, referenced, || defined, limit);
    let stack_end = if !pic && !first { align16(data_end) } else { 0 } + u128::from(size);
    let high = u128::from(reserved).max(stack_end);
    let expected = if !referenced && !defined { high } else { high.div_ceil(16) * 16 };
    assert_eq!(actual.is_ok(), expected <= u128::from(limit));
    if let Ok(base) = actual {
        assert!(u128::from(base) == expected);
        assert!(base >= stack.top && base >= reserved && base <= limit);
        kani::cover!(first && !pic && referenced && !defined && expected > high, "reference alone requests alignment");
        kani::cover!(!referenced && defined && expected > high, "synthetic definition requests alignment");
        kani::cover!(!referenced && !defined && base & 15 != 0 && base == limit, "unaligned end fits exactly");
        kani::cover!(
            pic && !first && size == 0 && data_end & 15 != 0 && base == data_end,
            "PIC keeps the exact data end"
        );
        kani::cover!(first && reserved > data_end && base == reserved, "reserved tail governs heap");
    } else {
        kani::cover!(expected > u128::from(u64::MAX), "heap alignment overflow");
        kani::cover!(high <= u128::from(limit) && expected <= u128::from(u64::MAX), "alignment exceeds limit");
    }
}
