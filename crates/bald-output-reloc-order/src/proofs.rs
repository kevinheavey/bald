#[kani::proof]
#[kani::unwind(5)]
fn scatter_is_a_stable_bijection() {
    let categories = kani::any::<[u8; 4]>().map(|c| c & 3);
    let mut counts = [[0; 4]; 2];
    for i in 0..4 {
        counts[i / 2][usize::from(categories[i])] += 1;
    }
    let starts = super::chunk_starts(&counts);
    assert_eq!(starts.len(), 2);
    let mut mask = 0u8;
    let ids = [0usize, 1, 2, 3];
    for c in 0..2 {
        let r = c * 2..c * 2 + 2;
        super::scatter(&ids[r.clone()], &categories[r], starts[c], |slot, &i| {
            let mut rank = 0;
            for j in 0..4 {
                rank += usize::from((categories[j], j) < (categories[i], i));
            }
            assert_eq!(slot, rank);
            assert!(slot < 4);
            let bit = 1 << slot;
            assert_eq!(mask & bit, 0);
            mask |= bit;
        });
    }
    assert_eq!(mask, 15);
    kani::cover!(categories == [3, 0, 0, 3], "ties across chunks");
}
