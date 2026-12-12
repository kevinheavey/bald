#[kani::proof]
#[kani::unwind(5)]
fn stable_coarse_cursors() {
    // Two runs, two coarse groups. Exercise both the final scatter and
    // the case in which a low bit remains for the per-group pass.
    let keys: [u8; 4] = kani::any();
    let shift = usize::from(kani::any::<bool>());
    let groups = keys.map(|k| usize::from(k >> shift & 1));
    let count = |a: usize| u32::from(groups[a] == 0) + u32::from(groups[a + 1] == 0);
    let (a, b) = (count(0), count(2));
    let mut runs = [vec![a, 2 - a], vec![b, 2 - b]];
    let mut ends = Vec::with_capacity(2);
    super::prefix_groups(&mut runs, 2, &mut ends);
    assert_eq!((ends[0], ends[1]), ((a + b) as usize, 4));
    let i: usize = kani::any();
    kani::assume(i < 4);
    let g = groups[i];
    let index = runs[i / 2][g] + u32::from(i % 2 == 1 && groups[i - 1] == g);
    let rank = (0..4).filter(|&j| (groups[j], j) < (g, i)).count();
    assert_eq!(index as usize, rank);
    kani::cover!(i == 3 && g == groups[0] && shift == 0, "tie across runs");
}
#[kani::proof]
#[kani::unwind(5)]
fn fine_scatter_is_stable() {
    let base = if kani::any() { 0 } else { 2 };
    let keys = kani::any::<[bool; 4]>().map(|low| base + u32::from(low));
    let mut order = [0, 1, 2, 3];
    super::fine_order(&mut order, &keys, base as usize / 2, 1);
    let i: usize = kani::any();
    kani::assume(i < 4);
    let rank = (0..4).filter(|&j| (keys[j], j) < (keys[i], i)).count();
    assert_eq!(order[rank], i as u32);
    kani::cover!(keys[0] == 3 && keys[1] == 2 && keys[2] == 3 && keys[3] == 2, "interleaved equal buckets");
}

// Use two two-entry runs. Observe each actual write before sorting the
// low bits, then compare the final permutation with strict stable ranks.
#[kani::proof]
#[kani::unwind(5)]
fn both_scatter_passes_preserve_stable_ranks() {
    let shift = u32::from(kani::any::<bool>());
    let keys = kani::any::<[u8; 4]>().map(|k| u32::from(k) & ((2 << shift) - 1));
    let mut cursors = [super::group_counts(&keys[..2], shift, 2), super::group_counts(&keys[2..], shift, 2)];
    let mut ends = Vec::with_capacity(2);
    super::prefix_groups(&mut cursors, 2, &mut ends);
    assert_eq!(ends[1], 4);
    let mut output = [u32::MAX; 4];
    let mut written = [false; 4];
    let out = super::SharedMut::new(&mut output);
    let mut write = |slot: usize, position| {
        assert!(!written[slot]);
        written[slot] = true;
        // SAFETY: the bitmap checks bounds and uniqueness.
        unsafe { out.write(slot, position) };
    };
    // Run 1 may finish first. Slot ownership is independent of order.
    super::scatter_run(&keys[2..], &mut cursors[1], shift, 2, &mut write);
    super::scatter_run(&keys[..2], &mut cursors[0], shift, 0, &mut write);
    assert!(written.into_iter().all(|x| x));
    let i = kani::any_where(|i: &usize| *i < 4);
    let rank = (0..4).filter(|&j| (keys[j], j) < (keys[i], i)).count();
    if shift != 0 {
        // Only the group containing the symbolic rank can write it.
        let group = usize::from(rank >= ends[0]);
        let (a, b) = output.split_at_mut(ends[0]);
        let positions = if group == 0 { a } else { b };
        super::fine_order(positions, &keys, group, 1);
    }
    assert_eq!(output[rank], i as u32);
    kani::cover!(shift == 0 && keys[0] == keys[3], "exact bucket tie across runs");
    kani::cover!(shift == 1 && keys[0] == 3 && keys[2] == 2 && ends[0] == 2, "low bit reorders runs");
    kani::cover!(shift == 1 && ends[0] == 0, "empty group");
}
