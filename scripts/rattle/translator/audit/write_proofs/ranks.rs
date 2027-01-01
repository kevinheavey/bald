#[kani::proof]
#[kani::unwind(6)]
fn mark_and_scatter() {
    use std::sync::atomic::AtomicU64;
    let keys = kani::any::<[u8; 3]>().map(|x| (x & 127) as usize);
    let [a, b, c] = keys;
    let left = [(a, a), (b, b)];
    let right = [(c, c)];
    let words = [AtomicU64::new(0), AtomicU64::new(0)];
    let first_left = kani::any();
    let first_right = kani::any();
    if first_left {
        mark_ordinals(&words, &left);
        mark_ordinals(&words, &right);
    } else {
        mark_ordinals(&words, &right);
        mark_ordinals(&words, &left);
    }
    let words = words.map(AtomicU64::into_inner);
    let counts = words.map(|w| w.count_ones() as usize);
    let (starts, count) = ordinal_starts::<4096>(&words, &[counts[0] + counts[1]]);
    let (single, sum) = ordinal_starts::<1>(&words, &counts);
    assert_eq!(starts.len(), 2);
    assert_eq!(single.len(), 2);
    assert_eq!(starts[0], single[0]);
    assert_eq!(starts[1], single[1]);
    assert_eq!(count, sum);
    let distinct = a != b && a != c && b != c;
    let valid = a < 67 && b < 67 && c < 67;
    let accepted = validate_ordinals(&words, count, keys.len(), 67).is_ok();
    assert_eq!(accepted, valid && distinct, "duplicate and padding rejection");
    kani::cover!(!accepted && !distinct && valid, "duplicate");
    kani::cover!(!accepted && distinct && !valid, "padding");
    if !accepted {
        return;
    }
    kani::cover!(a == 66 && b == 63 && c == 64 && first_left && first_right, "cross word in reverse job order");
    assert_eq!(count, 3);
    let mut out = Vec::<usize>::with_capacity(count);
    let slots = SharedInit::new(&mut out.spare_capacity_mut()[..count]);
    let mut done = [false; 3];
    let mut put = |i: usize, key: usize| {
        assert!(i < 3 && !done[i], "rank in range and unique");
        assert_eq!(i, (a < key) as usize + (b < key) as usize + (c < key) as usize, "exact rank");
        done[i] = true;
        unsafe { slots.write(i, key) };
    };
    if first_right {
        emit_ordinals(&words, &starts, right, &mut put);
        emit_ordinals(&words, &starts, left, &mut put);
    } else {
        emit_ordinals(&words, &starts, left, &mut put);
        emit_ordinals(&words, &starts, right, &mut put);
    }
    assert!(done[0] && done[1] && done[2], "all slots initialized");
    unsafe { out.set_len(count) };
    assert!(out[0] < out[1] && out[1] < out[2], "strict ordinal order");
}
