#[kani::proof]
#[kani::unwind(4)]
fn least_monotone_shift() {
    let mut state = super::Renumber::default();
    let mut previous = None;
    let (mut shift, mut cursor) = (0u64, 0u64);
    for (rank, last) in kani::any::<[(u32, u32); 3]>() {
        let base = u64::from(rank);
        if previous != Some(rank) && base + shift < cursor {
            shift = cursor - base;
        }
        cursor = base.max(u64::from(last)) + shift + 2;
        let result = state.place(rank, last);
        if cursor > u64::from(u32::MAX) {
            assert!(result.is_none());
            kani::cover!(shift > 0, "shift exhausts ranks");
            return;
        }
        assert_eq!(result, Some(shift as u32));
        assert_eq!(u64::from(state.next), cursor);
        kani::cover!(previous == Some(rank) && shift > 0, "repeated shifted rank");
        previous = Some(rank);
    }
}
#[kani::proof]
#[kani::unwind(6)]
fn one_step_per_group_run() {
    let groups: [u8; 5] = kani::any();
    let inputs = groups.map(|group| super::Input {
        group: group.into(),
        kind: bald_args_common::InputKind::File("".into()),
        direct: true,
        script_applied: false,
        as_needed: false,
        copy_needed: false,
        whole_archive: false,
        weak: false,
        lazy: false,
        binary: false,
        link_static: false,
    });
    let base: u32 = kani::any();
    kani::assume(base <= u32::MAX - 5 * 1024);
    let ranks = super::scan_ranks(&inputs, base);
    assert_eq!(ranks.len(), 5);
    for i in 0..5 {
        let joins = (1..=i).filter(|&j| groups[j] != 0 && groups[j] == groups[j - 1]).count();
        assert_eq!(ranks[i], base + 1024 * ((i + 1 - joins) as u32));
    }
    kani::cover!(groups == [1, 1, 0, 0, 1], "split group with consecutive ungrouped inputs");
}
