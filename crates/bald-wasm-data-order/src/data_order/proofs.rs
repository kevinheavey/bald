#[kani::proof]
#[kani::unwind(6)]
fn stable_rank_permutation() {
    let segments = kani::any::<[u8; 4]>().map(|r| (r % 5, 0usize));
    let order = super::counting_order(&segments);
    assert_eq!(order.len(), 4);
    for i in 0..4 {
        let mut rank = 0;
        for j in 0..4 {
            rank += usize::from((segments[j].0, j) < (segments[i].0, i));
        }
        assert_eq!(order[rank], i as u32);
    }
    kani::cover!(segments[0] == segments[2] && segments[1] < segments[0], "stable ties after movement");
}
