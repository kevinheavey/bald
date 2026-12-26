use crate::Result;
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
///
/// The result of each item is in its place; `None` if one is missing.
pub fn map_all<T: Sync, R: Send>(
    threads: usize,
    items: &[T],
    weight: impl Fn(&T) -> usize,
    map: impl Fn(&T) -> R + Sync,
) -> Option<Vec<R>> {
    let bytes = items.iter().fold(0usize, |bytes, item| bytes.saturating_add(weight(item)));
    let threads = threads.min(items.len()).min(bytes / BYTES_PER_THREAD + 1);
    if threads <= 1 {
        return Some(items.iter().map(map).collect());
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
    slots.into_iter().collect()
}

/// Parts of a buffer that threads fill.
pub trait Parts: Sync {
    /// Where part `i` begins. It ends where the next one begins.
    fn start(&self, i: usize) -> usize;
    /// How much work part `i` is, in bytes.
    fn weight(&self, i: usize) -> usize;
    fn fill(&self, i: usize, part: &mut [u8]) -> Result<()>;
}

/// Cut `data` into the first `count` of `parts` and let each be filled once,
/// on scoped threads. What is before the first part stays as it is. The
/// starts must be in order.
pub fn fill_parts<P: Parts>(threads: usize, data: &mut [u8], count: usize, parts: &P) -> Result<()> {
    let mut cut = Vec::with_capacity(count);
    let mut rest = data;
    for i in (0..count).rev() {
        let (head, part) = rest.split_at_mut_checked(parts.start(i)).ok_or("parts of a buffer out of order")?;
        rest = head;
        cut.push((i, bald_par::Mutex::new(Some(part))));
    }
    map_all(
        threads,
        &cut,
        |&(i, _)| parts.weight(i),
        |(i, part)| parts.fill(*i, part.with(Option::take).ok_or("part of a buffer filled twice")?),
    )
    .ok_or("incomplete cache batch")?
    .into_iter()
    .collect()
}

/// [`map_all`], where a missing result is an error.
pub fn parallel_map<T: Sync, R: Send>(
    threads: usize,
    items: &[T],
    weight: impl Fn(&T) -> usize,
    map: impl Fn(&T) -> R + Sync,
) -> std::io::Result<Vec<R>> {
    map_all(threads, items, weight, map).ok_or_else(|| std::io::Error::other("incomplete cache batch"))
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

#[test]
fn parts_are_filled_once_each_in_their_places() {
    struct Numbered<'a>(&'a [usize], usize, AtomicUsize);
    impl Parts for Numbered<'_> {
        fn start(&self, i: usize) -> usize {
            self.0[i]
        }
        fn weight(&self, _: usize) -> usize {
            self.1
        }
        fn fill(&self, i: usize, part: &mut [u8]) -> Result<()> {
            self.2.fetch_add(1, Ordering::Relaxed);
            part.fill(i as u8);
            if part.len() == 1 { Err("short part") } else { Ok(()) }
        }
    }
    for (threads, weight) in [(1, 0), (4, BYTES_PER_THREAD)] {
        let filled = |starts: &[usize]| {
            let (mut data, parts) = ([9u8; 8], Numbered(starts, weight, AtomicUsize::new(0)));
            let done = fill_parts(threads, &mut data, starts.len(), &parts);
            (done, data, parts.2.into_inner())
        };
        assert_eq!(filled(&[2, 2, 5]), (Ok(()), [9, 9, 1, 1, 1, 2, 2, 2], 3));
        assert_eq!(filled(&[]), (Ok(()), [9; 8], 0));
        assert_eq!(filled(&[0, 7]).0, Err("short part"));
        assert_eq!(filled(&[4, 3]).0, Err("parts of a buffer out of order"));
        assert_eq!(filled(&[9]).0, Err("parts of a buffer out of order"));
    }
}
