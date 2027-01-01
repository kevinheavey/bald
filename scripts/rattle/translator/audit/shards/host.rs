//! The native side owns the actual Bald pool. It borrows buffers only
//! during a synchronous call. No runtime, pointer or job is retained by
//! a worker after the iterator completes.
use bald_par::{Par, ParIteratorExt};
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};
use rayon::{ThreadPool, ThreadPoolBuilder};
use std::cell::{OnceCell, RefCell};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;

#[derive(Default)]
struct Trace {
    workers: AtomicUsize,
    active: AtomicUsize,
    peak: AtomicUsize,
    jobs: AtomicUsize,
    bytes: AtomicUsize,
    success: AtomicUsize,
}

struct Session {
    pool: ThreadPool,
    threads: Vec<JoinHandle<()>>,
    state: Arc<State>,
}

struct State {
    trace: Option<Trace>,
    sections: Trace,
    initializes: AtomicUsize,
    width: usize,
}

thread_local! {
    static POOL: RefCell<Option<Session>> = const { RefCell::new(None) };
    static WORKER: OnceCell<Arc<State>> = const { OnceCell::new() };
    static BLOCKING: RefCell<Option<rayon::BlockingSection>> = const { RefCell::new(None) };
}

// A grouped section can start its own sharded decode. Enter the current
// worker's pool for nested calls. The coordinator installs the root job.
fn schedule<T: Send>(f: impl FnOnce(&Par, &State) -> T + Send) -> T {
    POOL.with_borrow(|p| {
        if let Some(session) = p {
            Par::install(&session.pool, |par| f(par, &session.state))
        } else {
            WORKER.with(|w| {
                let state = w.get().unwrap();
                assert_eq!(rayon::current_num_threads(), state.width);
                Par::enter(|par| f(par, state))
            })
        }
    })
}

fn state<T>(f: impl FnOnce(&State) -> T) -> T {
    POOL.with_borrow(|p| match p {
        Some(pool) => f(&pool.state),
        None => WORKER.with(|w| f(w.get().unwrap())),
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn shards_open(n: usize, trace: bool) {
    assert!((1..=16).contains(&n));
    let threads = Mutex::new(Vec::new());
    let state = Arc::new(State {
        trace: trace.then(Trace::default),
        sections: Trace::default(),
        initializes: AtomicUsize::new(0),
        width: n,
    });
    let pool = ThreadPoolBuilder::new()
        .num_threads(n)
        .spawn_handler(|worker| {
            let worker_state = state.clone();
            let t = std::thread::Builder::new().stack_size(8 << 20).spawn(move || {
                WORKER.with(|w| assert!(w.set(worker_state).is_ok()));
                worker.run()
            })?;
            threads.lock().unwrap().push(t);
            Ok(())
        })
        .build()
        .unwrap();
    let width = Par::install(&pool, |_| rayon::current_num_threads());
    assert_eq!(width, n);
    let pool = Session { pool, threads: threads.into_inner().unwrap(), state };
    POOL.with_borrow_mut(|p| assert!(p.replace(pool).is_none()));
}

#[unsafe(no_mangle)]
pub extern "C" fn shards_width() -> usize {
    state(|s| s.width)
}

#[unsafe(no_mangle)]
pub extern "C" fn shards_close() {
    let Session { pool, threads, .. } = POOL.take().unwrap();
    drop(pool);
    for thread in threads {
        thread.join().unwrap();
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shards_trace(out: *mut usize) {
    state(|s| {
        let mut values = [0; 11];
        for (at, trace) in [(0, s.trace.as_ref().unwrap()), (5, &s.sections)] {
            assert_eq!(trace.active.load(SeqCst), 0);
            values[at..at + 5].copy_from_slice(&[
                trace.workers.load(SeqCst),
                trace.peak.load(SeqCst),
                trace.jobs.load(SeqCst),
                trace.bytes.load(SeqCst),
                trace.success.load(SeqCst),
            ]);
        }
        values[10] = s.initializes.load(SeqCst);
        unsafe { std::ptr::copy_nonoverlapping(values.as_ptr(), out, values.len()) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn shards_execute(
    src: *const u8,
    len: usize,
    out: *mut u8,
    capacity: usize,
    width: usize,
    bounds: *const usize,
    count: usize,
    sums: *mut u32,
    combine: bool,
    context: usize,
    job: extern "C" fn(usize, usize, usize, usize, usize, usize) -> u64,
) -> bool {
    // The shim passes live, disjoint borrows. Construct every piece by
    // indexing the original input allocation, checking the range again.
    let input = unsafe { std::slice::from_raw_parts(src, len) };
    let out = unsafe { std::slice::from_raw_parts_mut(out, capacity) };
    let ranges = unsafe { std::slice::from_raw_parts(bounds, count * 2) };
    assert_eq!(out.len().div_ceil(width), count);
    let pieces: Vec<_> = ranges.as_chunks::<2>().0.iter().map(|&[begin, end]| &input[begin..end]).collect();
    schedule(|par, session| {
        let call = |i, bytes: &mut [u8], piece: &[u8]| {
            session.record(bytes.len(), || {
                job(
                    context,
                    i,
                    bytes.as_mut_ptr().expose_provenance(),
                    bytes.len(),
                    piece.as_ptr().expose_provenance(),
                    piece.len(),
                )
            })
        };
        // Preserve Rayon's indexed order, cancellation, and the
        // distinction between None and Some(0) on the wire.
        if combine {
            par.chunks_mut(out, width)
                .zip(par.into_iter(pieces))
                .enumerate()
                .map(|(i, (bytes, piece))| {
                    let value = call(i, bytes, piece);
                    assert!(value == 0 || value >> 32 == 1);
                    (value != 0).then_some(value as u32)
                })
                .collect::<Option<Vec<_>>>()
        } else {
            par.chunks_mut(out, width)
                .zip(par.into_iter(pieces))
                .all(|(bytes, piece)| call(0, bytes, piece) == 1)
                .then(Vec::new)
        }
    })
    .is_some_and(|values| {
        if combine {
            assert_eq!(values.len(), count);
            unsafe { std::ptr::copy_nonoverlapping(values.as_ptr(), sums, count) }
        }
        true
    })
}

impl State {
    fn record(&self, len: usize, op: impl FnOnce() -> u64) -> u64 {
        self.observed(self.trace.as_ref(), len, op)
    }

    fn observed(&self, trace: Option<&Trace>, len: usize, op: impl FnOnce() -> u64) -> u64 {
        if let Some(trace) = trace {
            let worker = rayon::current_thread_index().unwrap();
            assert!(worker < self.width);
            trace.workers.fetch_or(1 << worker, SeqCst);
            trace.jobs.fetch_add(1, SeqCst);
            trace.bytes.fetch_add(len, SeqCst);
            trace.peak.fetch_max(1 + trace.active.fetch_add(1, SeqCst), SeqCst);
        }
        let result = op();
        if let Some(trace) = trace {
            trace.active.fetch_sub(1, SeqCst);
            if result != 0 {
                trace.success.fetch_add(1, SeqCst);
            }
        }
        result
    }
}

// Each job receives only its index and a shared, bounded chunk. The
// worker writes one result into guest memory. No Vec or reference to
// the result crosses the boundary. Join before releasing the borrow.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn shards_encode(
    src: *const u8,
    len: usize,
    width: usize,
    context: usize,
    job: extern "C" fn(usize, usize, usize, usize) -> u64,
) {
    let input = unsafe { std::slice::from_raw_parts(src, len) };
    schedule(|par, session| {
        par.chunks(input, width)
            .enumerate()
            .map(|(i, piece)| {
                let result =
                    session.record(piece.len(), || job(context, i, piece.as_ptr().expose_provenance(), piece.len()));
                assert_eq!(result, 1);
            })
            .collect::<Vec<_>>()
    });
}

// Keep the filtered indexes in real Rayon collection order. Each callback
// has one unique slot on the guest side, even when its result is an error.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn shards_sections(
    bounds: *const usize,
    count: usize,
    order: *mut usize,
    capacity: usize,
    context: usize,
    job: extern "C" fn(usize, usize) -> u64,
) -> usize {
    let bounds = unsafe { std::slice::from_raw_parts(bounds, count * 2) };
    let mut next = 0;
    let groups: Vec<_> = bounds
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&[start, end]| {
            assert!(start == next && start < end && end <= capacity);
            next = end;
            start..end
        })
        .collect();
    assert_eq!(next, capacity);
    let selected: Vec<_> = schedule(|par, session| {
        par.into_iter(groups)
            .with_max_len(1)
            .flat_map_iter(std::convert::identity)
            .filter_map_par(|_, index| {
                let value = session.observed(Some(&session.sections), index, || job(context, index));
                assert!(value <= 1);
                (value == 1).then_some(index)
            })
            .collect()
    });
    assert!(selected.len() <= capacity && selected.windows(2).all(|w| w[0] < w[1]));
    unsafe { std::ptr::copy_nonoverlapping(selected.as_ptr(), order, selected.len()) }
    selected.len()
}

// The two callers read cloned override maps sharing the same cached
// stream. As in the original client, either may get to the cell first.
#[unsafe(no_mangle)]
pub extern "C" fn shards_pair(context: usize, job: extern "C" fn(usize, usize) -> u64) {
    let pair = schedule(|par, _| par.join(|_| job(context, 0), |_| job(context, 1)));
    assert_eq!(pair, (1, 1));
}

// Keep Bald Rayon's real deadlock guard around the once-cell initializer.
#[unsafe(no_mangle)]
pub extern "C" fn shards_block(enter: bool) {
    if enter {
        BLOCKING.with_borrow_mut(|g| assert!(g.replace(rayon::BlockingSection::enter()).is_none()));
        state(|s| {
            s.initializes.fetch_add(1, SeqCst);
        });
    } else {
        drop(BLOCKING.take().unwrap());
    }
    assert_eq!(rayon::in_blocking_section(), enter);
}

// Parallel word and record swapping in the ELF byte-order helper. As
// with the decoders, every output sub-slice belongs to one callback.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn shards_swap(
    dst: *mut u8,
    len: usize,
    width: usize,
    context: usize,
    job: extern "C" fn(usize, usize, usize, usize) -> u64,
) {
    let bytes = unsafe { std::slice::from_raw_parts_mut(dst, len) };
    schedule(|par, session| {
        par.chunks_mut(bytes, width).enumerate().for_each(|(index, chunk)| {
            let value = session
                .record(chunk.len(), || job(context, index, chunk.as_mut_ptr().expose_provenance(), chunk.len()));
            assert_eq!(value, 1);
        });
    })
}
