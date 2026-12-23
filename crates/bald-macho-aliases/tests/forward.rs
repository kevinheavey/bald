use bald_macho_aliases::forward;

/// Pairs `parent[i] -> i`, listed in the order `i * step` visits them.
fn listed(parents: &[usize], step: usize) -> Vec<(usize, usize)> {
    (0..parents.len()).map(|i| i * step % parents.len()).map(|i| (parents[i], i)).collect()
}

#[test]
fn each_pair_follows_the_one_that_makes_its_real_name() {
    // Names past the list are definitions; the rest chain and branch.
    let parents: Vec<usize> = (0..101)
        .map(|i| match i {
            _ if i % 10 == 0 => 1000 + i,
            _ if i % 4 == 3 => i - 2,
            _ => i - 1,
        })
        .collect();
    for step in [1, 7, 50, 100] {
        let pairs = listed(&parents, step);
        let ordered = forward(pairs.clone());
        let mut sorted = (pairs.clone(), ordered.clone());
        sorted.0.sort_unstable();
        sorted.1.sort_unstable();
        assert_eq!(sorted.0, sorted.1);
        for (at, (real, _)) in ordered.iter().enumerate() {
            assert!(ordered.iter().position(|(_, alias)| alias == real).is_none_or(|made| made < at));
        }
    }
    let in_order: Vec<_> = (0..50).map(|i| (i, i + 1)).collect();
    assert_eq!(forward(in_order.clone()), in_order);
}

#[test]
fn cycles_stay_last_in_list_order() {
    let pairs = vec![("c", "d"), ("b", "a"), ("a", "b"), ("x", "y"), ("a", "c"), ("s", "s"), ("root", "x")];
    let expected = [("root", "x"), ("x", "y"), ("c", "d"), ("b", "a"), ("a", "b"), ("a", "c"), ("s", "s")];
    assert_eq!(forward(pairs), expected);
}
