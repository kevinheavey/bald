#[kani::proof]
#[kani::unwind(5)]
fn cached_queries_match_first_occurrence() {
    // Only order and equality matter. Indices distinguish duplicate keys.
    let keys: [u8; 4] = kani::any();
    let queries: [u8; 4] = kani::any();
    let mut lookup = super::ForwardLookup::new(|| 0..4usize, |&i| usize::from(keys[i]));
    for q in queries {
        assert_eq!(lookup.find(usize::from(q)), keys.iter().position(|&k| k == q));
    }
    kani::cover!(
        queries[0] < keys[0] && keys[0] == queries[1] && queries[1] == queries[2] && queries[3] < queries[2],
        "overshoot, hit, repeat and reverse"
    );
}
