use bald_test_support_par::{install, par};

fn order(utilities: &[Vec<u32>]) -> Vec<usize> {
    par(|par| bald_balanced_partition::order(par, utilities.to_vec()))
}

#[test]
fn swaps_gather_shared_utilities_and_keep_input_order_within_halves() {
    // Swapping 1 and 2 puts each utility in one half; the half holding the
    // first input comes first.
    assert_eq!(order(&[vec![1], vec![2], vec![1], vec![2]]), [0, 2, 1, 3]);
    // A utility every node has (here 0) contributes no gain.
    assert_eq!(order(&[vec![0, 1], vec![0, 2], vec![0, 1], vec![0, 2]]), [0, 2, 1, 3]);
    assert_eq!(order(&[vec![1], vec![1], vec![2], vec![2]]), [0, 1, 2, 3]);
    assert_eq!(order(&[vec![1], vec![2]]), [0, 1]);
    assert!(order(&[]).is_empty());
}

#[test]
fn the_order_does_not_depend_on_the_number_of_workers() {
    // Enough references to share the first splits between workers.
    let mut state = 0x7283_19a5u32;
    let utilities: Vec<Vec<u32>> = (0..12_000)
        .map(|_| {
            let mut list: Vec<u32> = (0..12)
                .map(|_| {
                    state ^= state << 13;
                    state ^= state >> 17;
                    state ^= state << 5;
                    // Skewed, so some utilities are common and some rare.
                    (state % 4096) * (state >> 20) / 4096
                })
                .collect();
            list.sort_unstable();
            list.dedup();
            list
        })
        .collect();
    let orders: Vec<_> = [1, 3, 8]
        .into_iter()
        .map(|threads| {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            install(&pool, |par| bald_balanced_partition::order(par, utilities.clone()))
        })
        .collect();
    let mut seen = orders[0].clone();
    seen.sort_unstable();
    assert!(seen.into_iter().eq(0..utilities.len()));
    assert!(orders.iter().all(|order| *order == orders[0]));
}

#[test]
fn heavily_shared_utilities_do_not_make_the_order_quadratic() {
    // Each node shares every utility with thousands of others, so most have
    // gaining partners that share it too. Looking for a better partner node
    // by node made such links take minutes.
    let utilities: Vec<Vec<u32>> =
        (0..60_000u32).map(|i| (0..12).map(|j| j * 64 + (i.wrapping_mul(2_654_435) >> j) % 64).collect()).collect();
    let mut result = order(&utilities);
    result.sort_unstable();
    assert!(result.into_iter().eq(0..utilities.len()));
}
