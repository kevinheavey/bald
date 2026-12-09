use bald_archive_providers::IdMemberOrder;

#[cfg(kani)]
fn check_provider_order(mut providers: IdMemberOrder, claims: [usize; 3]) {
    let prior: [bool; 3] = kani::any();
    for (index, selected) in prior.iter().copied().enumerate() {
        if selected {
            assert!(providers.select_member(index));
        }
    }
    let id: usize = kani::any();
    let first = (0..3).find(|&index| !prior[index] && claims[index] == id);
    assert_eq!(providers.first_unselected_provider(&id), first);

    let index: usize = kani::any();
    kani::assume(index < 3);
    let load: bool = kani::any();
    if load {
        assert_eq!(providers.select_member(index), !prior[index]);
    } else {
        providers.deselect(index);
    }
    let selected = |i: usize| if i == index { load } else { prior[i] };
    for i in 0..3 {
        assert_eq!(providers.is_selected(i), selected(i));
    }
    let next = (0..3).find(|&i| !selected(i) && claims[i] == id);
    assert_eq!(providers.first_unselected_provider(&id), next);
    kani::cover!(first.is_none() && next.is_some());
    kani::cover!(first.is_some() && next != first);
    kani::cover!(id == usize::MAX && next.is_none());
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn repeated_wasm_providers_preserve_member_order_across_selection_changes() {
    let order = IdMemberOrder::new(2, [[1], [0], [1]]).ok().unwrap();
    check_provider_order(order, [1, 0, 1]);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn unique_wasm_providers_preserve_member_order_across_selection_changes() {
    let order = IdMemberOrder::new_unique(3, [[1], [2], [0]]).ok().unwrap();
    check_provider_order(order, [1, 2, 0]);
}

#[test]
fn extraction_queue_obeys_changing_symbol_demand_and_forced_loads() {
    use bald_archive_providers::IdProviderQueue;

    let claims = [[1], [0], [1]];
    let ids = [0, 1, 2]; // Symbol 2 has no provider.
    for initial in 0u8..8 {
        for updated in 0u8..8 {
            for forced in [None, Some(0), Some(1), Some(2)] {
                let needed = |mask: u8, id: usize| mask & (1 << id) != 0;
                let mut order = IdMemberOrder::new(3, claims).unwrap();
                let mut queue = IdProviderQueue::default();
                queue.rebuild(&order, ids.iter().filter(|&&id| needed(initial, id)));
                let first = (0..3).find(|&i| needed(initial, claims[i][0]));
                assert_eq!(queue.select(&mut order, |id| needed(initial, id)), first);

                if let Some(i) = forced {
                    assert_eq!(order.select_member(i), first != Some(i));
                }
                for id in ids {
                    if needed(updated, id) && !needed(initial, id) {
                        queue.push(&order, id);
                    }
                }
                let available = |i| first != Some(i) && forced != Some(i);
                let next = (0..3).find(|&i| available(i) && needed(updated, claims[i][0]));
                assert_eq!(queue.select(&mut order, |id| needed(updated, id)), next);
                for i in 0..3 {
                    assert_eq!(order.is_selected(i), !available(i) || next == Some(i));
                }
            }
        }
    }
}
