#[kani::proof]
#[kani::unwind(5)]
fn counters_retain_repetitions_and_isolate_neighbors() {
    let hashes: [u64; 4] = kani::any();
    let probe: u64 = kani::any();
    let mut counts = super::Counters::new(4).unwrap();
    let mut hits = [0, 0];
    let mut exact = 0;
    for h in hashes {
        counts.insert(h);
        exact += i32::from(h == probe);
        for i in 0..2 {
            let slot = (probe >> (i * 32)) & 31;
            hits[i] += i32::from((h >> (i * 32)) & 31 == slot);
            let state = (counts.words[i] >> (slot * 2)) & 3;
            assert_eq!(
                state,
                match hits[i] {
                    0 => 0,
                    1 => 1,
                    _ => 3,
                }
            );
        }
        assert_eq!(counts.repeated(probe), hits[0] >= 2 && hits[1] >= 2);
        assert!(exact < 2 || counts.repeated(probe));
    }
    kani::cover!(exact == 0 && counts.repeated(probe), "collisions can only retain extra work");
}
