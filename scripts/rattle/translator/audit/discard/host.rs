use bald_input_page_discard::InputPages;
use bald_memory_advice::pages::page_size;
use bald_par::{Mutex, Par};
use memmap2::Mmap;
use std::os::unix::fs::FileExt;
use std::sync::atomic::Ordering;

pub struct Inputs {
    files: Vec<Mmap>,
    pool: rayon::ThreadPool,
    expected: Vec<(usize, usize)>,
    mapped_bytes: usize,
}

// The original discard method is compiled below against this borrowed
// representation so the native workers read the Rattle plan in place.
struct Borrowed<'a> {
    chunks: &'a [(usize, usize)],
    mapped_bytes: usize,
}

#[unsafe(no_mangle)]
pub extern "C" fn files_new(mode: usize) -> *mut Inputs {
    assert_eq!(page_size(), 4096);
    let total = match mode {
        0 => (256 << 20) - 1,
        1 => 256 << 20,
        2 => (320 << 20) + 77,
        _ => panic!(),
    };
    let mut files = Vec::new();
    for (i, len) in [4097, 1, 33 << 20, total - 4098 - (33 << 20)].into_iter().enumerate() {
        let f = tempfile::tempfile().unwrap();
        f.set_len(len as u64).unwrap();
        let byte = i as u8 + 10;
        f.write_all_at(&[byte], 0).unwrap();
        f.write_all_at(&[byte], (len - 1) as u64).unwrap();
        // SAFETY: Each file is private, fully initialized and never modified again.
        let map = unsafe { Mmap::map(&f).unwrap() };
        assert_eq!((map[0], map[len - 1]), (byte, byte));
        eprintln!("file {mode} {i} {:p} {len}", map.as_ptr());
        files.push(map);
    }
    let shards = [Mutex::new(vec![&files[2], &files[0]]), Mutex::new(vec![&files[3], &files[1]])];
    // SAFETY: read-only private fixture files retained for the test.
    let expected = unsafe { InputPages::from_shards(&shards) }.into_exit_ranges();
    drop(shards);
    assert_eq!(expected.is_empty(), mode == 0);
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    Box::into_raw(Box::new(Inputs { files, pool, expected, mapped_bytes: total }))
}

// All calls use the live opaque handle owned by the shim. Only the
// destructor consumes it. The files never move or change under a borrow.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn files_get(p: *const Inputs, i: usize) -> *const u8 {
    unsafe { &*p }.files[i].as_ptr()
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn files_len(p: *const Inputs, i: usize) -> usize {
    unsafe { &*p }.files[i].len()
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn files_drop(p: *mut Inputs) {
    drop(unsafe { Box::from_raw(p) });
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn files_submit(p: *const Inputs, data: *const usize, n: usize, workers: usize) -> bool {
    let owner = unsafe { &*p };
    if n % 2 != 0 || n / 2 != owner.expected.len() {
        return false;
    }
    // SAFETY: the shim borrows initialized words for this whole call.
    // Check the native tuple layout here, with no cross-compiler tuple ABI.
    const {
        type Pair = (usize, usize);
        assert!(size_of::<Pair>() == 16 && align_of::<Pair>() == 8);
        assert!(std::mem::offset_of!(Pair, 0) == 0 && std::mem::offset_of!(Pair, 1) == 8);
    }
    let chunks = unsafe { std::slice::from_raw_parts(data.cast::<(usize, usize)>(), n / 2) };
    if chunks != owner.expected {
        return false;
    }
    for &(addr, len) in chunks {
        eprintln!("chunk {addr:#x} {len}");
    }
    let plan = Borrowed { chunks, mapped_bytes: owner.mapped_bytes };
    Par::enter(|par| plan.discard(par, workers, Some(&owner.pool)));
    true
}
