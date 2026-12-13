// The same two conditional edges as the serial scan, one per group.
fn partition(reverse: bool) -> ArmedFdes {
    let edge =
        |i| ArmedFdeGroup { fdes: vec![Fde { func: node(i), lsda_start: 0, lsda_len: 1 }], lsdas: vec![node(i + 1)] };
    let (first, second) = if reverse { (3, 2) } else { (2, 3) };
    ArmedFdes { groups: vec![edge(first), edge(second)] }
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_split(_: &Par, _: &Live, _: &[ArmedFdeGroup]) -> Vec<InputSectionId> {
    unreachable!("one group must select the immediate-expansion path")
}

// When B was already live, D may be reached in the same scan as C if
// the B -> C group runs first. No ordinary edge is expanded here.
#[cfg(kani)]
fn pending_after_scan(before: u8, reverse: bool) -> u8 {
    let reach_c = before & B != 0;
    let reach_d = before & C != 0 || !reverse && reach_c;
    (u8::from(reach_c) * C | u8::from(reach_d) * D) & !before
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(rayon::in_blocking_section, outside_blocking_section)]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
#[kani::stub(std::vec::Vec::new, frontier)]
#[kani::stub(std::vec::Vec::push, enqueue)]
#[kani::unwind(6)]
fn two_group_activation_matches_the_new_frontier() {
    let storage = std::mem::ManuallyDrop::new(LinkStorage::new());
    let sections = [<Shdr as bytemuck::Zeroable>::zeroed(); 5];
    let object = file(&storage, &sections, &[]);
    let live = Live::recording(&[&object], false);
    let roots = kani::any::<u8>() & 15;
    let reverse = kani::any();
    mark(&live, roots);
    let groups = partition(reverse);
    let pending = pending_after_scan(roots, reverse);
    let found = bald_test_support_par::par(|par| activate_groups(par, &live, &groups.groups));
    let expected = frontier_ids(pending);
    assert_eq!(found.len(), expected.len());
    for i in 0..expected.len() {
        assert!(found[i] == expected[i]);
    }
    assert_eq!(bits(&live), roots | pending);
    kani::cover!(roots == B && pending == C, "reverse order defers D");
    kani::cover!(roots == B && pending == C | D, "forward order activates both");
    kani::cover!(roots == B | C && pending == D, "only new D is queued");
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn verified_split(_: &Par, live: &Live, groups: &[ArmedFdeGroup]) -> Vec<InputSectionId> {
    assert_eq!(groups.len(), 2);
    let reverse = groups[0].fdes[0].func == node(3);
    for (i, group) in groups.iter().enumerate() {
        let source = if reverse { 3 - i as u32 } else { 2 + i as u32 };
        assert_eq!(group.fdes.len(), 1);
        assert!(group.fdes[0].func == node(source));
        assert_eq!(group.fdes[0].lsda_start, 0);
        assert_eq!(group.fdes[0].lsda_len, 1);
        assert_eq!(group.lsdas.len(), 1);
        assert!(group.lsdas[0] == node(source + 1));
    }
    let pending = pending_after_scan(bits(live), reverse);
    mark(live, pending);
    frontier_ids(pending)
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(drain_pre, verified_drain)]
#[kani::stub(activate_groups, verified_split)]
#[kani::stub(activate_group, verified_activation)]
#[kani::stub(rayon::in_blocking_section, outside_blocking_section)]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
#[kani::stub(std::vec::Vec::new, frontier)]
#[kani::stub(std::vec::Vec::push, enqueue)]
#[kani::unwind(6)]
fn two_groups_reach_the_same_least_closed_set() {
    let roots = kani::any::<u8>() & 15;
    let reverse = kani::any();
    let global = kani::any();
    let local = kani::any();
    let live = check(roots, global, local, Phase::Split(reverse));
    kani::cover!(roots == A && reverse && live == 15, "reverse activation needs another pass");
    kani::cover!(roots == B | D && !reverse && live == 15, "multiple roots close the group and reach C");
    kani::cover!(roots == 0 && live == 0, "empty roots leave all sections dead");
}
