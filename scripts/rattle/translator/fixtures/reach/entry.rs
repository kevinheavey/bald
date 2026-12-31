use crossbeam_utils::atomic::AtomicCell;
type Entry = unsafe fn(&[u8]) -> usize;
static ENTRY: AtomicCell<Entry> = AtomicCell::new(first);
const _: () = assert!(AtomicCell::<Entry>::is_lock_free());

unsafe fn first(bytes: &[u8]) -> usize {
    bytes.len()
}

unsafe fn second(bytes: &[u8]) -> usize {
    bytes.len() / 2
}

#[inline(never)]
fn read_entry() -> Entry {
    ENTRY.load()
}
#[inline(never)]
fn write_entry(p: Entry) {
    ENTRY.store(p);
}
#[inline(never)]
fn swap_entry(p: Entry) -> Entry {
    ENTRY.swap(p)
}

fn main() {
    let bytes = [1u8, 2, 3, 4];
    let a = read_entry();
    write_entry(second);
    let b = swap_entry(first);
    let c = read_entry();
    // SAFETY: all stored entries accept any byte slice.
    unsafe {
        assert_eq!(a(&bytes), 4);
        assert_eq!(b(&bytes), 2);
        assert_eq!(c(&bytes), 4);
    }
}
