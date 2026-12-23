use bald_archive_providers::IdMemberOrder;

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
