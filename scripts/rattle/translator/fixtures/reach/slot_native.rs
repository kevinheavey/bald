// Original library and the same typed resolver as audit/atomic_slot.
// The benchmark uses the same loop body in both languages.
use core::sync::atomic::{AtomicUsize, Ordering};
use crossbeam_utils::atomic::AtomicCell;

type Entry = unsafe fn(&[u8]) -> usize;

static SLOT: AtomicCell<Entry> = AtomicCell::new(resolve);
static RESOLUTIONS: AtomicUsize = AtomicUsize::new(0);
const _: () = assert!(AtomicCell::<Entry>::is_lock_free());
const _: () = assert!(core::mem::size_of::<AtomicCell<Entry>>() == 8);
const _: () = assert!(core::mem::align_of::<AtomicCell<Entry>>() == 8);

#[inline(always)]
fn lookup(bytes: &[u8]) -> usize {
    let f = SLOT.load();
    unsafe { f(bytes) }
}

unsafe fn second(bytes: &[u8]) -> usize {
    bytes.len() ^ 1
}

#[cold]
unsafe fn resolve(bytes: &[u8]) -> usize {
    RESOLUTIONS.fetch_add(1, Ordering::Relaxed);
    let f: Entry = second;
    SLOT.store(f);
    unsafe { f(bytes) }
}
