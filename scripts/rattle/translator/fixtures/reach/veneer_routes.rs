//! The first target occurrence and the last route for a site are independent.
//! Derive their positions directly from the input periods.
use bald_par::Par;
use bald_veneer_routes::{VeneerRoutes, first_use_targets};
use rayon::ThreadPoolBuilder;

const SITES: usize = 65_521;
const TARGETS: usize = 257;

fn site(i: usize) -> u64 {
    0x8000_0000_0000_0000 + 4 * (i % SITES) as u64
}
fn target(i: usize) -> u64 {
    let n = i % TARGETS;
    if n == 0 { u64::MAX } else { ((n * 109) % TARGETS - 1) as u64 }
}

fn check(par: &Par, lengths: &[usize]) {
    let mut parts = Vec::new();
    let mut count = 0;
    for &len in lengths {
        let mut part = Vec::new();
        for _ in 0..len {
            part.push((site(count), target(count)));
            count += 1;
        }
        parts.push(part);
    }
    let targets = first_use_targets(par, &parts);
    assert_eq!(targets.len(), count.min(TARGETS));
    for (i, &addr) in targets.iter().enumerate() {
        assert_eq!(addr, target(i));
    }
    let routes = VeneerRoutes::from_parts(par, &parts);
    assert_eq!(routes.len(), count.min(SITES));
    let reader = routes.lookup().unwrap();
    for i in 0..routes.len() {
        let last = i + (count - 1 - i) / SITES * SITES;
        assert_eq!(reader.get(site(i)), Some(target(last)));
        assert_eq!(routes.get(site(i)), Some(target(last)));
    }
    assert_eq!(reader.get(0), None);
}

fn main() {
    for workers in [1, 2, 4] {
        let pool = ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        Par::install(&pool, |par| {
            assert_eq!(rayon::current_num_threads(), workers);
            check(par, &[]);
            check(par, &[0, 0, 0]);
            check(par, &[0, 1, 0, 9, 0]);
            check(par, &[23, 0, 233, 1, 0, 1]);
            check(par, &[65_535]);
            check(par, &[8, 65_528, 0]);
            check(par, &[65_537, 0, 1, 131_075]);
        });
        println!("workers={} first-targets=ok last-routes=ok cases=7", workers);
    }
}
