use bald_macho_incr_pull::rounds_pay;

/// A small image's rounds place up to 5,000 symbols each; a chain that
/// brings one object to life a round stops short of placing them all.
#[test]
fn only_closures_of_many_rounds_are_declined() {
    let rounds = |sizes: &mut dyn Iterator<Item = u64>| {
        let mut placed = 0;
        sizes.take_while(|symbols| (placed += symbols, rounds_pay(placed, 10_000).is_ok()).1).count()
    };
    assert_eq!(rounds(&mut std::iter::repeat_n(5_000, 16)), 16);
    assert!((300..500).contains(&rounds(&mut (1..5_000))));
}
