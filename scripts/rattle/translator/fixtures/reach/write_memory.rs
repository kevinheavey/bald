// Miri client. Use scoped threads directly to isolate the memory
// contracts, including provenance when the active Copy member changes.
use bald_parallel_write::{SeededOnce, SharedMut, UninitVec, assume_init_prefix, assume_init_prefix_mut};
use rt_initialized::InitializedSlice;
use rt_vec_parts::VecParts;
use std::hint::black_box;
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicUsize, Ordering};

#[repr(C)]
#[derive(Clone, Copy)]
struct Hot<'a> {
    mark: u8,
    item: &'a u64,
    check: [u64; 2],
}

fn publication(workers: usize) {
    let seed = Box::new([41u64, 17]);
    let builds = AtomicUsize::new(0);
    let once = black_box(SeededOnce::new(&*seed));
    assert!(once.get().is_none());
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let hot = once.get_or_init(|input| {
                    assert_eq!(input.as_ptr(), seed.as_ptr());
                    assert_eq!(builds.fetch_add(1, Ordering::Relaxed), 0);
                    std::thread::yield_now();
                    Hot { mark: 7, item: &input[1], check: *input }
                });
                assert_eq!(hot.mark, 7);
                assert_eq!(*hot.item, 17);
                assert_eq!(once.get().unwrap().check, [41, 17]);
            });
        }
    });
    // Move the hot slot containing padding and a live reference.
    let moved = black_box(once);
    let value = moved.get_or_init(|_| panic!("second initialization"));
    assert!(std::ptr::eq(value.item, &seed[1]));
    assert_eq!(*value.item, 17);
    assert_eq!(builds.load(Ordering::Relaxed), 1);
}

#[repr(align(64))]
struct Token<'a>(&'a AtomicUsize, Box<usize>);

impl Drop for Token<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

fn transfer<T>(v: Vec<T>) -> Vec<T> {
    let before = (v.as_ptr(), v.len(), v.capacity());
    let (base, n, cap) = VecParts::into_raw_parts(v);
    assert_eq!(before, (base.cast_const(), n, cap));
    // SAFETY: use the same layout, length and allocation, exactly once.
    unsafe { Vec::from_raw_parts(base, n, cap) }
}

fn scatter(workers: usize) {
    let count = AtomicUsize::new(0);
    let len = workers * 2;
    let mut output = UninitVec::with_spare::<3>(len);
    let base = output.slots_mut().as_ptr();
    let writer = output.writer();
    let mut marks = vec![0usize; len + 2];
    let view = SharedMut::new(&mut marks);
    std::thread::scope(|scope| {
        for worker in 0..workers {
            let counter = &count;
            scope.spawn(move || {
                let start = worker * 2;
                // SAFETY: every writer owns one distinct pair in both buffers.
                unsafe {
                    let pair = view.range(start + 1..start + 3);
                    for (i, item) in pair.iter_mut().enumerate() {
                        *item = start + i + 10;
                        writer.write(start + i, Token(counter, Box::new(*item)));
                    }
                }
            });
        }
    });
    assert_eq!(marks[0], 0);
    assert_eq!(marks[len + 1], 0);
    for (i, mark) in marks[1..len + 1].iter().enumerate() {
        assert_eq!(*mark, i + 10);
    }
    // SAFETY: joined all threads and covered every non-spare slot.
    let mut data = transfer(unsafe { output.assume_init() });
    assert_eq!(data.as_ptr(), base.cast());
    assert!(data.capacity() >= len + 3);
    for i in len..len + 3 {
        data.push(Token(&count, Box::new(10 + i)));
    }
    assert_eq!(data.as_ptr(), base.cast());
    for (i, item) in data.iter().enumerate() {
        assert_eq!(*item.1, i + 10);
    }
    assert_eq!(count.load(Ordering::Relaxed), 0);
    drop(data);
    assert_eq!(count.load(Ordering::Relaxed), len + 3);
}

fn prefix() {
    let mut room = [MaybeUninit::uninit(); 3];
    room[0].write(7u64);
    room[1].write(5);
    // SAFETY: only [0,2) has been written. End each borrow before
    // acquiring another one. Exercise both the public and extension APIs.
    unsafe {
        let values = assume_init_prefix_mut(&mut room, 2);
        values[1] += 9;
        assert_eq!(assume_init_prefix(&room, 2), &[7, 14]);
        let values = InitializedSlice::assume_init_mut(&mut room[..2]);
        values.swap(0, 1);
        assert_eq!(InitializedSlice::assume_init_ref(&room[..2]), &[14, 7]);
        assert!(assume_init_prefix(&room[3..], 0).is_empty());
    }
    // Intentionally violate the unsafe precondition only inside the
    // interpreter. No native binary contains the invalid read.
    #[cfg(miri)]
    if std::env::args().nth(1).as_deref() == Some("unwritten") {
        black_box(unsafe { assume_init_prefix(&room, 3)[2] });
    }
}

// Deliberately break the disjointness premise only under Miri. The
// barrier orders the start, not the two writes that follow it.
#[cfg(miri)]
fn overlap() {
    let gate = std::sync::Barrier::new(2);
    let mut bytes = [0u8; 5];
    let view = SharedMut::new(&mut bytes);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            gate.wait();
            unsafe { view.write(2, 17) };
        });
        gate.wait();
        unsafe { view.write(2, 23) };
    });
}

// Two writers touch different bytes. The first writer still cannot
// lend the complete allocation to a function while the second writes
// through a copy. Use a nested call to isolate aliasing from races.
#[cfg(miri)]
fn writer_borrows(whole: bool) {
    fn first(left: &mut [u8], view: SharedMut<'_, u8>) {
        // SAFETY: only valid when the first writer borrowed byte 0 alone.
        let right = unsafe { view.range(1..2) };
        right[0] = 2;
        left[0] = 1;
    }
    let mut bytes = [0u8; 2];
    let view = SharedMut::new(&mut bytes);
    // Deliberately violate the whole-slice contract only under Miri.
    let left = if whole { unsafe { view.as_mut_slice() } } else { unsafe { view.range(0..1) } };
    first(left, view);
    assert_eq!(bytes, [1, 2]);
}

fn main() {
    #[cfg(miri)]
    if std::env::args().nth(1).as_deref() == Some("overlap") {
        overlap();
    }
    #[cfg(miri)]
    writer_borrows(std::env::args().nth(1).as_deref() == Some("whole"));
    prefix();
    for n in [1, 2, 4] {
        scatter(n);
        publication(n);
    }
    assert_eq!(transfer(vec![(); 3]).len(), 3);
    println!("memory checks passed");
}
