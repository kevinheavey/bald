//! The native side owns the actual Bald pool. It borrows buffers only
//! during a synchronous call. No runtime, pointer or job is retained by
//! a worker after the iterator completes.
use bald_par::Par;
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};
use rayon::{ThreadPool, ThreadPoolBuilder};
use std::cell::RefCell;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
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
    trace: Option<Trace>,
    width: usize,
}

thread_local! {
    static POOL: RefCell<Option<Session>> = const { RefCell::new(None) };
}

#[unsafe(no_mangle)]
pub extern "C" fn shards_open(n: usize, trace: bool) {
    assert!((1..=16).contains(&n));
    let threads = Mutex::new(Vec::new());
    let pool = ThreadPoolBuilder::new()
        .num_threads(n)
        .spawn_handler(|worker| {
            let t = std::thread::Builder::new().stack_size(8 << 20).spawn(move || worker.run())?;
            threads.lock().unwrap().push(t);
            Ok(())
        })
        .build()
        .unwrap();
    let width = Par::install(&pool, |_| rayon::current_num_threads());
    assert_eq!(width, n);
    let pool = Session { pool, threads: threads.into_inner().unwrap(), trace: trace.then(Trace::default), width };
    POOL.with_borrow_mut(|p| assert!(p.replace(pool).is_none()));
}

#[unsafe(no_mangle)]
pub extern "C" fn shards_width() -> usize {
    POOL.with_borrow(|p| p.as_ref().unwrap().width)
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
    POOL.with_borrow_mut(|p| {
        let trace = std::mem::take(p.as_mut().unwrap().trace.as_mut().unwrap());
        assert_eq!(trace.active.into_inner(), 0);
        let values = [
            trace.workers.into_inner(),
            trace.peak.into_inner(),
            trace.jobs.into_inner(),
            trace.bytes.into_inner(),
            trace.success.into_inner(),
        ];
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
    POOL.with_borrow(|p| {
        let session = p.as_ref().unwrap();
        Par::install(&session.pool, |par| {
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
    })
    .is_some_and(|values| {
        if combine {
            assert_eq!(values.len(), count);
            unsafe { std::ptr::copy_nonoverlapping(values.as_ptr(), sums, count) }
        }
        true
    })
}

impl Session {
    fn record(&self, len: usize, op: impl FnOnce() -> u64) -> u64 {
        if let Some(trace) = &self.trace {
            let worker = rayon::current_thread_index().unwrap();
            assert!(worker < self.width);
            trace.workers.fetch_or(1 << worker, SeqCst);
            trace.jobs.fetch_add(1, SeqCst);
            trace.bytes.fetch_add(len, SeqCst);
            trace.peak.fetch_max(1 + trace.active.fetch_add(1, SeqCst), SeqCst);
        }
        let result = op();
        if let Some(trace) = &self.trace {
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
    POOL.with_borrow(|p| {
        let session = p.as_ref().unwrap();
        Par::install(&session.pool, |par| {
            par.chunks(input, width)
                .enumerate()
                .map(|(i, piece)| {
                    let result = session
                        .record(piece.len(), || job(context, i, piece.as_ptr().expose_provenance(), piece.len()));
                    assert_eq!(result, 1);
                })
                .collect::<Vec<_>>()
        });
    });
}
