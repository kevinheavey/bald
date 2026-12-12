//! Running independent tasks on a fixed number of threads.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

fn message(panic: &(dyn std::any::Any + Send)) -> String {
    panic
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| panic.downcast_ref::<&str>().map(|text| (*text).to_owned()))
        .unwrap_or_else(|| "task panicked".to_owned())
}

/// Run `task(0..count)` on `jobs` threads, taking indices in order, and
/// return each result at its index. A panic counts as that task's error.
/// After the first error no further task starts; those left are `None`.
pub fn parallel<T: Send>(
    jobs: usize,
    count: usize,
    task: &(dyn Fn(usize) -> Result<T, String> + Sync),
) -> Vec<Option<Result<T, String>>> {
    let next = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let worker = || {
        let mut done = Vec::new();
        while !stop.load(Ordering::Relaxed) {
            let index = next.fetch_add(1, Ordering::Relaxed);
            if index >= count {
                break;
            }
            let result = catch_unwind(AssertUnwindSafe(|| task(index))).unwrap_or_else(|panic| Err(message(&*panic)));
            if result.is_err() {
                stop.store(true, Ordering::Relaxed);
            }
            done.push((index, result));
        }
        done
    };
    let mut results: Vec<Option<Result<T, String>>> = (0..count).map(|_| None).collect();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..jobs.clamp(1, count.max(1))).map(|_| scope.spawn(worker)).collect();
        for handle in workers {
            for (index, result) in handle.join().unwrap_or_default() {
                results[index] = Some(result);
            }
        }
    });
    results
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn results_keep_task_order() {
        let results = parallel(3, 50, &|index| Ok(index * 2));
        assert_eq!(
            results.into_iter().map(|result| result.unwrap().unwrap()).collect::<Vec<_>>(),
            (0..50).map(|i| i * 2).collect::<Vec<_>>()
        );
    }

    #[test]
    fn an_error_stops_new_tasks() {
        let results = parallel(1, 5, &|index| if index == 1 { panic!("broken") } else { Ok(index) });
        assert_eq!(results[0], Some(Ok(0)));
        assert_eq!(results[1], Some(Err("broken".to_owned())));
        assert!(results[2..].iter().all(Option::is_none));
    }
}
