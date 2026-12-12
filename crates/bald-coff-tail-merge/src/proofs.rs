#[kani::proof]
#[kani::unwind(10)]
fn reverse_lexicographic_across_word_boundary() {
    let left: [u8; 9] = kani::any();
    let right: [u8; 9] = kani::any();
    kani::assume(!left.contains(&0) && !right.contains(&0));
    let a = &left[..7 + usize::from(kani::any::<u8>() % 3)];
    let b = &right[..7 + usize::from(kani::any::<u8>() % 3)];
    assert_eq!(super::reversed_cmp(a, b), a.iter().rev().cmp(b.iter().rev()));
    kani::cover!(a.len() == 9 && b.len() == 9 && a[0] != b[0] && a[1..] == b[1..], "equal last word");
}
#[kani::proof]
#[kani::unwind(4)]
fn shared_tails_read_back() {
    let [a, b, c, d, e]: [u8; 5] = kani::any();
    kani::assume(a != 0 && b != 0 && c != 0 && d != 0 && e != 0);
    let table = [0, 0, 0, 0, a, b, 0, c, d, 0, e, 0];
    let names = [&table[4..6], &table[7..9], &table[10..11]];
    let mut keys =
        vec![super::name_key(names[0], 4, 0), super::name_key(names[1], 7, 1), super::name_key(names[2], 10, 2)];
    for (i, j) in [(0, 1), (1, 2), (0, 1)] {
        if super::compare(&table, &keys[i], &keys[j]).is_gt() {
            keys.swap(i, j);
        }
    }
    let (bytes, offsets) = super::pack(&table, keys);
    for i in 0..3 {
        let at = offsets[i] as usize;
        assert!(at >= 4);
        let end = at + names[i].len();
        assert_eq!(&bytes[at..end], names[i]);
        assert_eq!(bytes[end], 0);
    }
    let same = (a, b) == (c, d);
    let suffix = b == e || d == e;
    assert_eq!(bytes.len(), 7 + 3 * usize::from(!same) + 2 * usize::from(!suffix));
    assert_eq!(offsets[0] == offsets[1], same);
    if suffix {
        assert!(offsets[2] == offsets[0] + 1 || offsets[2] == offsets[1] + 1);
    }
    kani::cover!(same && suffix, "duplicate and suffix");
}
