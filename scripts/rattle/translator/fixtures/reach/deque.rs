// Normal operations must not lose work, execute it twice or drop a value
// before handing it off. Verify the owner and thieves in parallel.
use crossbeam_deque::{Injector, Steal, Worker};
use std::sync::Barrier;
use std::sync::atomic::{
    AtomicBool, AtomicUsize,
    Ordering::{AcqRel, Acquire, Release},
};

const COUNT: usize = 32768;
static TAKEN: [AtomicUsize; COUNT] = [const { AtomicUsize::new(0) }; COUNT];
static DESTROYED: [AtomicUsize; COUNT] = [const { AtomicUsize::new(0) }; COUNT];
static CANCELLED: AtomicBool = AtomicBool::new(false);
static FINISHED: AtomicUsize = AtomicUsize::new(0);

// Match the scheduler's erased data pointer and job entry point. Each
// pointer refers to a stable element owned by the calling scope.
#[repr(C)]
struct Work<'a> {
    pointer: *const (),
    execute_fn: unsafe fn(*const ()),
    ids: std::marker::PhantomData<&'a usize>,
}

// The backing IDs are immutable and live until after all queues are dropped.
unsafe impl Send for Work<'_> {}
unsafe impl Sync for Work<'_> {}

unsafe fn even(raw: *const ()) {
    let id = unsafe { *raw.cast::<usize>() };
    assert_eq!(id % 2, 0, "mismatched entry point");
    assert_eq!(TAKEN[id].fetch_add(1, AcqRel), 0);
}

unsafe fn odd(raw: *const ()) {
    let id = unsafe { *raw.cast::<usize>() };
    assert_eq!(id % 2, 1, "mismatched entry point");
    assert_eq!(TAKEN[id].fetch_add(1, AcqRel), 0);
}

impl Work<'_> {
    fn id(&self) -> usize {
        unsafe { *self.pointer.cast::<usize>() }
    }
}

fn make(id: &usize) -> Work<'_> {
    Work {
        ids: std::marker::PhantomData,
        pointer: (id as *const usize).cast(),
        execute_fn: if *id % 2 == 0 { even } else { odd },
    }
}

impl Drop for Work<'_> {
    fn drop(&mut self) {
        let id = self.id();
        assert_eq!(TAKEN[id].load(Acquire), if CANCELLED.load(Acquire) { 0 } else { 1 });
        assert_eq!(DESTROYED[id].fetch_add(1, Release), 0);
    }
}

fn finish(job: Work<'_>) {
    unsafe { (job.execute_fn)(job.pointer) };
    drop(job);
    FINISHED.fetch_add(1, Release);
}

fn check() {
    assert_eq!(FINISHED.swap(0, AcqRel), COUNT);
    for i in 0..COUNT {
        assert_eq!(TAKEN[i].swap(0, AcqRel), 1);
        assert_eq!(DESTROYED[i].swap(0, AcqRel), 1);
    }
}

fn order(lifo: bool) {
    let ids: Vec<usize> = (0..COUNT).collect();
    let worker = if lifo { Worker::new_lifo() } else { Worker::new_fifo() };
    for id in &ids {
        worker.push(make(id));
    }
    let stealer = worker.stealer();
    for i in 0..COUNT / 2 {
        let job = worker.pop().unwrap();
        assert_eq!(job.id(), if lifo { COUNT - i - 1 } else { i * 2 });
        finish(job);
        let job = stealer.steal().success().unwrap();
        assert_eq!(job.id(), if lifo { i } else { i * 2 + 1 });
        finish(job);
    }
    assert!(worker.pop().is_none() && stealer.steal().is_empty());
    check();
}

fn run(lifo: bool) {
    let ids: Vec<usize> = (0..COUNT).collect();
    let local = if lifo { Worker::new_lifo() } else { Worker::new_fifo() };
    let queue = Injector::new();
    let steal = local.stealer();
    for i in 0..COUNT / 4 {
        local.push(make(&ids[i]))
    }
    for i in COUNT / 4..COUNT / 2 {
        queue.push(make(&ids[i]))
    }
    let start = Barrier::new(4);
    std::thread::scope(|scope| {
        for i in 0usize..3 {
            let (queue, start, steal) = (&queue, &start, steal.clone());
            scope.spawn(move || {
                let work = if i % 2 == 0 { Worker::new_lifo() } else { Worker::new_fifo() };
                start.wait();
                while FINISHED.load(Acquire) < COUNT {
                    if let Some(job) = work.pop() {
                        finish(job);
                        continue;
                    }
                    let item = match queue.steal_batch_and_pop(&work) {
                        Steal::Empty => {
                            if i == 0 {
                                steal.steal()
                            } else {
                                steal.steal_batch_and_pop(&work)
                            }
                        }
                        other => other,
                    };
                    match item {
                        Steal::Success(job) => finish(job),
                        Steal::Retry => std::hint::spin_loop(),
                        Steal::Empty => std::thread::yield_now(),
                    }
                }
                assert!(work.is_empty());
            });
        }
        start.wait();
        for i in COUNT / 2..COUNT {
            local.push(make(&ids[i]));
            if i % 5 == 0 {
                if let Some(job) = local.pop() {
                    finish(job)
                }
            }
        }
        while let Some(job) = local.pop() {
            finish(job)
        }
    });
    assert!(queue.is_empty() && local.is_empty() && steal.is_empty());
    check();
    println!("{} paired jobs with lifo={} executed and dropped once", COUNT, lifo);
}

fn cancel() {
    let ids: Vec<usize> = (0..COUNT).collect();
    let worker = Worker::new_lifo();
    let global = Injector::new();
    let last = worker.stealer();
    CANCELLED.store(true, Release);
    for id in &ids {
        if *id % 2 == 0 {
            worker.push(make(id));
        } else {
            global.push(make(id));
        }
    }
    drop(worker);
    drop(global);
    for i in 0..COUNT {
        assert_eq!(DESTROYED[i].load(Acquire), i % 2);
    }
    drop(last);
    for d in &DESTROYED {
        assert_eq!(d.swap(0, AcqRel), 1);
    }
    CANCELLED.store(false, Release);
}

fn main() {
    // Separate uncontended cost from the parallel stress test.
    match std::env::args().count() {
        2 => {
            for _ in 0..8 {
                order(true);
                order(false);
            }
            println!("checked {} ordered pairs of jobs", 8 * COUNT);
        }
        3 => {
            for _ in 0..4 {
                run(true);
                run(false);
            }
        }
        _ => {
            order(true);
            order(false);
            cancel();
            run(true);
            run(false);
        }
    }
}
