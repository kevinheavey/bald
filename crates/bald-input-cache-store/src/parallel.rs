use std::sync::atomic::{AtomicUsize, Ordering};

/// The work worth a thread of its own: hashing or copying this much takes
/// a few hundred microseconds, against tens to start and join a thread.
const BYTES_PER_THREAD: usize = 4 << 20;

/// Map `items` on scoped threads, largest first. The teardown child hashes
/// every input byte twice; on one thread that took seconds on debug links.
/// Capped so the child leaves room for a link that starts while it runs,
/// and by the bytes to do: a helper per [`BYTES_PER_THREAD`] of `weight`.
/// A small link's cache took four rounds of fifteen fresh threads for
/// under a millisecond of hashing and copying each, and in a parallel build
/// the exits of those threads contend on one kernel lock with every other
/// link's (Firedancer's 497 links at -j96 took 1.4 s instead of 0.75 s).
pub(super) fn parallel_map<T: Sync, R: Send>(
    threads: usize,
    items: &[T],
    weight: impl Fn(&T) -> usize,
    map: impl Fn(&T) -> R + Sync,
) -> std::io::Result<Vec<R>> {
    let bytes = items.iter().fold(0usize, |bytes, item| bytes.saturating_add(weight(item)));
    let threads = threads.min(items.len()).min(bytes / BYTES_PER_THREAD + 1);
    if threads <= 1 {
        return Ok(items.iter().map(map).collect());
    }
    let mut order: Vec<usize> = (0..items.len()).collect();
    order.sort_unstable_by_key(|&index| std::cmp::Reverse(weight(&items[index])));
    let next = AtomicUsize::new(0);
    let worker = || {
        let mut done = Vec::new();
        while let Some(&index) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
            done.push((index, map(&items[index])));
        }
        done
    };
    let mut slots: Vec<Option<R>> = std::iter::repeat_with(|| None).take(items.len()).collect();
    bald_execution::threads::scope(|scope| {
        let helpers: Vec<_> = (1..threads).map(|_| scope.spawn(worker)).collect();
        let own = worker();
        for (index, value) in helpers
            .into_iter()
            .flat_map(|helper| helper.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
            .chain(own)
        {
            slots[index] = Some(value);
        }
    });
    // A partial batch can never reach the positional cache writer. Collect
    // consumes the existing slots, retaining unwind cleanup for owned rows.
    slots.into_iter().collect::<Option<_>>().ok_or_else(|| std::io::Error::other("incomplete cache batch"))
}

#[test]
fn completion_preserves_order_and_drops_partial_work() {
    use std::sync::Arc;
    let items = [3, 1, 4, 2];
    let weight = |i: &usize| *i * BYTES_PER_THREAD;
    assert!(parallel_map(4, &[], weight, |i| *i).unwrap().is_empty());
    let actual = parallel_map(4, &items, weight, |&i| if i == 4 { Err(i) } else { Ok(i) }).unwrap();
    assert_eq!(actual, [Ok(3), Ok(1), Err(4), Ok(2)]);
    let live = Arc::new(());
    let panic = std::panic::catch_unwind(|| {
        parallel_map(4, &items, weight, |&i| {
            assert_ne!(i, 1);
            live.clone()
        })
    });
    assert!(panic.is_err());
    assert_eq!(Arc::strong_count(&live), 1);
}
