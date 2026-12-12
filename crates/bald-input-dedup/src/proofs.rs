#[kani::proof]
#[kani::unwind(5)]
fn removed_indices_repair_all_boundaries() {
    let [first, second] = kani::any::<[usize; 2]>();
    kani::assume(first < second && second < 4);
    let removed = [first, second];
    let gone = |i| i == first || i == second;
    let mut positions = [4, 2];
    // A symbolic boundary includes the one-past-end position.
    let i: usize = kani::any();
    kani::assume(i <= 4);
    positions[0] = i as u32;
    let mut keep = super::survivors(&mut positions, &removed);
    let mut rank = 0;
    for j in 0..4 {
        if j == i {
            assert_eq!(positions[0], rank);
        }
        if j == 2 {
            assert_eq!(positions[1], rank);
        }
        assert_eq!(keep(), !gone(j));
        if !gone(j) {
            rank += 1;
        }
    }
    if i == 4 {
        assert_eq!(positions[0], rank);
    }

    kani::cover!(i == 4 && rank == 2, "unsorted boundaries with two survivors");
}
#[kani::proof]
#[kani::unwind(4)]
fn retain_new_sonames_and_promote_required_providers() {
    // Model an already built last-insert-wins provider map. Zero is a
    // non-DSO. The bool records whether an input is as-needed.
    let lld: bool = kani::any();
    let prior: [(u8, bool); 2] = kani::any();
    let incoming: [(u8, bool); 3] = kani::any();

    let mut providers = [None; 3];
    for (i, (name, optional)) in prior.into_iter().enumerate() {
        kani::assume(name < 3);
        if name != 0 && (lld || !optional) {
            providers[name as usize] = Some(i);
        }
    }
    let mut forced = Vec::with_capacity(3);
    let (mut kept, mut needed) = (0, 0);
    for (name, optional) in incoming {
        kani::assume(name < 3);
        let matches = |(key, flag): (u8, bool)| name != 0 && name == key && (lld || !flag);
        let owner = if matches(prior[1]) {
            Some(1)
        } else if matches(prior[0]) {
            Some(0)
        } else {
            None
        };
        let keep = super::keep_library(providers[name as usize], optional, lld, &mut forced);
        assert_eq!(keep, owner.is_none());
        if let Some(owner) = owner {
            if lld && !optional {
                assert_eq!(forced[needed], owner);
                needed += 1;
            }
        } else {
            kept += 1;
        }
    }
    assert_eq!(forced.len(), needed);
    kani::cover!(kept == 1 && needed == 1 && prior[1].1 && forced[0] == 1, "promote earlier optional DSO");
}
