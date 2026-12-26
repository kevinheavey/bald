#![expect(clippy::disallowed_methods, reason = "a test starts its own pool, and tests the iterators themselves")]
use bald_par::Par;
use rayon::prelude::*;

/// The first failure in the order of the items is the one a serial loop
/// returns, whichever thread fails first.
#[test]
fn the_first_failure_is_returned() {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let mut seed = 7u64;
    let mut next = |below: usize| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize % below
    };
    for round in 0..600 {
        let len = [1, 7, 100, 5000][round % 4];
        let mut bad: Vec<usize> = (0..next(6)).map(|_| next(len)).collect();
        bad.sort_unstable();
        // The first failure is the last to come.
        let try_one = |index: usize| -> Result<usize, usize> {
            if bad.binary_search(&index).is_err() {
                return Ok(index);
            }
            if index == bad[0] {
                std::thread::sleep(std::time::Duration::from_micros(200));
            }
            Err(index)
        };
        let expected: Result<Vec<usize>, usize> = (0..len).map(try_one).collect();
        Par::install(&pool, |par| {
            assert_eq!(par.into_iter(0..len).map(try_one).collect::<Result<Vec<_>, _>>(), expected);
            let nested = par
                .into_iter(0..len.div_ceil(10))
                .flat_map(|ten| (10 * ten..(10 * ten + 10).min(len)).into_par_iter().map(try_one));
            assert_eq!(nested.collect::<Result<Vec<_>, _>>(), expected);
            let inline = (par.into_iter(0..len.div_ceil(10)))
                .flat_map_iter(|ten| (10 * ten..(10 * ten + 10).min(len)).map(try_one));
            assert_eq!(inline.collect::<Result<Vec<_>, _>>(), expected);
            let each = par.into_iter(0..len).try_for_each(|index| try_one(index).map(drop));
            assert_eq!(each, expected.as_ref().map(drop).map_err(|&index| index));
            let sum = par.into_iter(0..len).map(try_one).try_reduce(|| 0, |a, b| Ok(a + b));
            assert_eq!(sum, expected.as_ref().map(|all| all.iter().sum()).map_err(|&index| index));
        });
    }
}
