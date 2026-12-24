#![forbid(unsafe_code)]

//! Parallel work that starts in order.

/// `run(0..count)`, each started after those before it. A worker that takes
/// one while it waits within another goes on with that after the one.
pub fn in_order<T: Send + Sync>(
    par: &bald_par::Par,
    count: usize,
    run: impl Fn(&bald_par::Par, usize) -> T + Sync,
) -> Vec<T> {
    struct Work<T, F> {
        next: std::sync::atomic::AtomicUsize,
        done: Vec<bald_par::Once<T>>,
        run: F,
    }
    fn step<'scope, T: Send + Sync, F: Fn(&bald_par::Par, usize) -> T + Sync>(
        work: &'scope Work<T, F>,
        par: &bald_par::Par,
        scope: bald_par::Scope<'_, 'scope>,
    ) {
        let at = work.next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if let Some(done) = work.done.get(at) {
            let _ = done.set((work.run)(par, at));
            scope.spawn(move |par, scope| step(work, par, scope));
        }
    }
    let done = (0..count).map(|_| bald_par::Once::new()).collect();
    let work = Work { next: Default::default(), done, run };
    par.in_place_scope(|_, scope| {
        for _ in 0..rayon::current_num_threads() {
            scope.spawn(|par, scope| step(&work, par, scope));
        }
    });
    work.done.into_iter().map(|done| done.into_inner().expect("the scope ran every one")).collect()
}

#[cfg(test)]
mod tests {
    #[test]
    fn results_keep_their_order_through_nested_work() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            for count in [0, 1, 1000] {
                // Work within the work, for which its worker waits.
                let done = super::in_order(par, count, |par, at| par.join(|_| at, |_| at * 2));
                assert!(done.into_iter().eq((0..count).map(|at| (at, at * 2))));
            }
        });
    }
}
