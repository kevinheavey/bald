#[kani::proof]
#[kani::unwind(10)]
fn first_folded_difference_wins() {
    let a: [u8; 9] = kani::any();
    let b: [u8; 9] = kani::any();
    let mut expected = std::cmp::Ordering::Equal;
    for i in 0..9 {
        let x = a[i].to_ascii_lowercase();
        let y = b[i].to_ascii_lowercase();
        if x != y {
            expected = x.cmp(&y);
            break;
        }
    }
    assert_eq!(super::compare_folded(&a, &b), expected);
    kani::cover!(a[0] == b'A' && b[0] == b'a' && a[8] != b[8] && expected.is_gt(), "case tie with different tail");
}
#[kani::proof]
#[kani::unwind(5)]
fn first_owner_across_two_chunks() {
    // Low bit selects one of two shards. Two distinct names may collide.
    let names: [u8; 4] = kani::any();
    // Both chunks contain a collision candidate in shard zero.
    kani::assume(names[0] & 1 == 0 && names[1] & 1 == 0 && names[2] & 1 == 1 && names[3] & 1 == 0);
    let buckets = [vec![vec![0, 1], vec![]], vec![vec![3], vec![2]]];
    let mut out = [None; 4];
    for shard in 0..2 {
        let mut seen = [None; 4];
        super::visit_shard(&buckets, shard, |index| {
            let i = index as usize;
            assert_eq!(usize::from(names[i] & 1), shard);
            let key = usize::from(names[i] & 3);
            let owner = *seen[key].get_or_insert(i);
            assert!(out[i].replace(owner).is_none());
        });
    }
    let i: usize = kani::any();
    kani::assume(i < 4);
    assert_eq!(out[i], names.iter().position(|&x| x & 3 == names[i] & 3));
    kani::cover!(
        out[3] == Some(0) && names[1] & 3 != names[0] & 3 && names[0] & 1 == names[1] & 1,
        "collision then cross-chunk duplicate"
    );
}
