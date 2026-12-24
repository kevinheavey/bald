//! Independent LLVM compilations on threads of their own.
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// Run each of `items` on up to `threads` threads, or as many as there are
/// CPUs for 0, in no fixed order. Once one has `failed`, only those before it
/// are sure to run.
pub fn until_failure<I: Sync, T: Send>(
    items: &[I],
    threads: usize,
    run: impl Fn(&I) -> T + Sync,
    failed: impl Fn(&T) -> bool + Sync,
) -> Vec<T> {
    // As much stack as LLVM's own threads have.
    const STACK: usize = 8 << 20;
    let threads = match threads {
        0 => std::thread::available_parallelism().map_or(1, usize::from),
        threads => threads,
    };
    let (next, stop) = (AtomicUsize::new(0), AtomicBool::new(false));
    let work = || {
        let mut done = Vec::new();
        while !stop.load(Ordering::Relaxed)
            && let Some(item) = items.get(next.fetch_add(1, Ordering::Relaxed))
        {
            let result = run(item);
            // Items before this one have started, and will finish.
            stop.fetch_or(failed(&result), Ordering::Relaxed);
            done.push(result);
        }
        done
    };
    std::thread::scope(|scope| {
        // This thread does the work of any the system refuses to make.
        let workers: Vec<_> = (1..threads.min(items.len()))
            .map_while(|_| std::thread::Builder::new().stack_size(STACK).spawn_scoped(scope, work).ok())
            .collect();
        let mut done = work();
        for worker in workers {
            done.extend(worker.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        }
        done
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn every_item_runs_until_one_fails() {
        for threads in [0, 1, 3, 100] {
            let items: Vec<usize> = (0..50).collect();
            let mut all = super::until_failure(&items, threads, |&n| n, |_| false);
            all.sort_unstable();
            assert_eq!(all, items);
            let mut some = super::until_failure(&items, threads, |&n| n, |&n| n == 7);
            some.sort_unstable();
            assert_eq!(some[..8], items[..8]);
        }
    }
}
