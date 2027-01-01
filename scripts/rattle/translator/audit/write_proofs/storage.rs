// Include only in the disposable verifier crate with the actual Bald
// definitions. A length of zero is intentional, including at either end.
fn small() -> usize {
    (kani::any::<u8>() & 3) as usize
}

#[kani::proof]
#[kani::unwind(9)]
fn disjoint_ranges() {
    let (a, b) = (small(), small());
    let mut data = [0u8; 8];
    let view = SharedMut::new(&mut data);
    // SAFETY: [1,1+a) and [1+a,1+a+b) are disjoint and inside [1,7).
    let left = unsafe { view.range(1..1 + a) };
    let source = [53u8, 54, 55];
    unsafe { view.copy_from_nonoverlapping(1 + a, source.as_ptr(), b) };
    for (i, item) in left.iter_mut().enumerate() {
        *item = 11 + i as u8;
    }
    for i in 0..8 {
        let expected = if i == 0 || i > a + b {
            0
        } else if i <= a {
            10 + i as u8
        } else {
            52 + (i - a) as u8
        };
        assert_eq!(data[i], expected, "range and guard bytes");
    }
    kani::cover!(a == 0 && b == 3, "empty first interval");
    kani::cover!(a == 3 && b == 3, "full intervals");
}

// Split the four allocation sizes before symbolic execution. A single
// symbolic layout makes the allocator model disproportionately large.
fn check_spare<const N: usize>(reversed: bool) {
    let n = N;
    let mut output = UninitVec::<u32>::with_spare::<3>(n);
    assert_eq!(output.slots_mut().len(), n, "spare is not exposed");
    let start = output.slots_mut().as_mut_ptr().cast::<u32>();
    let slots = output.writer();
    assert_eq!(slots.len(), n, "spare is not exposed");
    for job in 0..n {
        let i = if reversed { n - 1 - job } else { job };
        unsafe { slots.write(i, (41 + i) as u32) };
    }
    // SAFETY: the two possible job orders both cover every live index.
    let mut live = unsafe { output.assume_init() };
    assert_eq!(live.len(), n);
    assert!(live.capacity() >= n + 3, "capacity preserved");
    assert_eq!(live.as_mut_ptr(), start, "allocation preserved");
    live.push((41 + n) as u32);
    live.push((42 + n) as u32);
    live.push((43 + n) as u32);
    assert_eq!(live.as_mut_ptr(), start);
    for i in 0..n + 3 {
        assert_eq!(live[i], (41 + i) as u32, "published prefix and spare");
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn spare_to_live() {
    let order = kani::any();
    check_spare::<0>(order);
    check_spare::<1>(order);
    check_spare::<2>(order);
    check_spare::<3>(order);
    kani::cover!(order, "all lengths reverse");
    kani::cover!(!order, "all lengths forward");
}
