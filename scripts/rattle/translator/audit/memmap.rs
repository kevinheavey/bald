// Linked with the locked Rust package, the generated Rust control, and Rattle.
use memmap2::{Advice, MmapMut, MmapOptions, RemapOptions};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};

const PAGE: usize = 4096;
const FIRST: usize = PAGE * 3 + 71;
const BIG: usize = PAGE * 9 + 57;
const SMALL: usize = PAGE + 9;
const OFFSET: usize = 2 * PAGE + 833;

fn byte(n: usize) -> u8 {
    ((n * 31 + 13) % 251) as u8
}

fn assert_data(data: &[u8], size: usize, offset: usize) {
    assert_eq!(data.len(), size);
    for i in 0..size {
        assert_eq!(data[i], byte(i + offset));
    }
}

fn grow(data: &mut MmapMut) -> std::io::Result<()> {
    let address = data.as_ptr();
    // SAFETY: this is an unshared anonymous mapping. No live reference
    // or slice is kept across the address change.
    let result = unsafe { data.remap(BIG, RemapOptions::new().may_move(true)) };
    if result.is_err() {
        assert_eq!(address, data.as_ptr());
        assert_data(data.as_ref(), FIRST, 0);
    }
    result?;
    assert_eq!(data.len(), BIG);
    assert_data(&data[..FIRST], FIRST, 0);
    for i in FIRST..BIG {
        assert_eq!(data[i], 0);
    }
    data[BIG - 1] = 193;
    let address = data.as_ptr();
    // SAFETY: the mapping is still ours and gets smaller in place.
    let result = unsafe { data.remap(SMALL, RemapOptions::new()) };
    assert_eq!(address, data.as_ptr());
    if result.is_err() {
        assert_eq!(data.len(), BIG);
        assert_eq!(data[BIG - 1], 193);
        assert_data(&data[..FIRST], FIRST, 0);
    }
    result?;
    assert_data(data.as_ref(), SMALL, 0);
    Ok(())
}

fn anonymous(split: bool) -> std::io::Result<()> {
    let mut data = MmapMut::map_anon(FIRST)?;
    let p = data.as_ptr();
    let slice: &mut [u8] = data.as_mut();
    assert_eq!(slice.as_ptr(), p);
    assert_eq!(slice.len(), FIRST);
    for i in 0..FIRST {
        assert_eq!(slice[i], 0);
        slice[i] = byte(i);
    }
    let bad = data.flush_range(FIRST, 1).unwrap_err();
    assert_eq!(bad.raw_os_error(), None);
    assert_eq!(bad.kind(), std::io::ErrorKind::InvalidInput);
    assert!(data.advise_range(Advice::Normal, FIRST + 1, 0).is_err());
    data.flush_range(PAGE + 7, 177)?;
    data.flush_async_range(13, PAGE)?;
    data.advise_range(Advice::Random, 2 * PAGE + 11, 37)?;
    // MADV_RANDOM on a single page can split the range into three
    // different VMAs. Restore the common policy before asking the
    // kernel to resize it, except when exercising that failure path.
    if !split {
        data.advise_range(Advice::Normal, 2 * PAGE + 11, 37)?;
    }
    data.lock()?;
    data.unlock()?;
    let frozen = data.make_read_only()?;
    assert_data(frozen.as_ref(), FIRST, 0);
    let mut writable = frozen.make_mut()?;
    grow(&mut writable)?;
    drop(writable);
    let empty = MmapMut::map_anon(0)?;
    assert_eq!(empty.len(), 0);
    Ok(())
}

// The Python driver exclusively owns the file. It passes an open
// read/write fd, keeps the length fixed, and reads only after we exit.
fn file_backed(fd: i32, len: usize) {
    let mut opts = MmapOptions::new();
    opts.offset(OFFSET as u64).len(len);
    {
        // SAFETY: the backing file is stable and covers both extents.
        let mut data = unsafe { opts.map(fd) }.unwrap();
        assert_data(data.as_ref(), len, OFFSET);
        assert_eq!(data.as_ptr().addr() % PAGE, OFFSET % PAGE);
        unsafe { data.remap(BIG, RemapOptions::new().may_move(true)) }.unwrap();
        assert_data(data.as_ref(), BIG, OFFSET);
        assert_eq!(data.as_ptr().addr() % PAGE, OFFSET % PAGE);
        unsafe { data.remap(SMALL, RemapOptions::new()) }.unwrap();
        assert_data(data.as_ref(), SMALL, OFFSET);
    }
    if len > 0 {
        // SAFETY: no concurrent access. Check that file bytes are
        // unchanged after dropping this private copy-on-write view.
        let mut private = unsafe { opts.map_copy(fd) }.unwrap();
        assert_data(private.as_ref(), len, OFFSET);
        private[0] ^= 255;
        private.flush().unwrap();
        drop(private);
        let mut shared = unsafe { opts.map_mut(fd) }.unwrap();
        assert_data(shared.as_ref(), len, OFFSET);
        shared[len - 1] ^= 127;
        shared.flush_range(len - 1, 1).unwrap();
    }
}

static ARRIVED: AtomicUsize = AtomicUsize::new(0);
const THREADS: usize = 4;
const ROUNDS: usize = 4096;
const BATCH: usize = 32;
unsafe extern "C" {
    fn __errno_location() -> *mut i32;
}

fn worker(number: usize) -> (usize, usize) {
    // SAFETY: the slot is live for this thread. Only the integer address
    // is reported after the thread exits. No libc call between the write
    // and the check, including while waiting for the other writers.
    let slot = unsafe { __errno_location() };
    let mut checked = 0;
    for round in 0..ROUNDS {
        let value = (round * THREADS + number + 1) as i32;
        unsafe {
            *slot = value;
        }
        // Force live, distinct simultaneous writes in each batch. Spinning
        // at every read can require thousands of scheduler time slices
        // when the launcher has fewer CPUs than workers.
        if round % BATCH == 0 {
            ARRIVED.fetch_add(1, Ordering::AcqRel);
            while ARRIVED.load(Ordering::Acquire) < (round / BATCH + 1) * THREADS {
                std::hint::spin_loop();
            }
        }
        let result = rt_errno::Error::last_os_error();
        assert_eq!(result.raw_os_error(), Some(value));
        checked += 1;
    }
    (slot.addr(), checked)
}

fn threads() {
    let mut handles = Vec::new();
    for i in 0..THREADS {
        handles.push(std::thread::spawn(move || worker(i)));
    }
    let mut seen = Vec::new();
    let mut total = 0;
    for handle in handles {
        let (address, count) = handle.join().unwrap();
        assert!(address != 0 && !seen.contains(&address));
        seen.push(address);
        total += count;
    }
    assert_eq!(ARRIVED.load(Ordering::Acquire), ROUNDS.div_ceil(BATCH) * THREADS);
    println!("{total}");
}

fn measure(rounds: usize) {
    for _ in 0..rounds {
        let mut data = MmapMut::map_anon(black_box(FIRST)).unwrap();
        black_box(data.as_mut_ptr());
        // SAFETY: this process owns the whole anonymous map.
        unsafe { data.remap(BIG, RemapOptions::new().may_move(true)) }.unwrap();
        black_box(data.as_mut_ptr());
        unsafe { data.remap(SMALL, RemapOptions::new()) }.unwrap();
        black_box(data.as_mut_ptr());
    }
    println!("{rounds}");
}

fn main() {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("threads") => threads(),
        Some("measure") => measure(args.next().unwrap().parse().unwrap()),
        Some("file") => {
            let fd = args.next().unwrap().parse::<i32>().unwrap();
            let len = args.next().unwrap().parse::<usize>().unwrap();
            file_backed(fd, len);
            println!("{len}");
        }
        other => match anonymous(other == Some("split")) {
            Ok(()) => println!("ok"),
            Err(e) => println!("error {}", e.raw_os_error().unwrap()),
        },
    }
}
