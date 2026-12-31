use crossbeam_utils::atomic::AtomicCell;
type Entry = unsafe fn(&[u8]) -> usize;
unsafe fn first(s: &[u8]) -> usize {
    s.len()
}
unsafe fn second(s: &[u8]) -> usize {
    s.len() / 2
}
const _: () = assert!(AtomicCell::<Entry>::is_lock_free());
fn main() {
    let cell: AtomicCell<Entry> = AtomicCell::new(first);
    let a = cell.load();
    cell.store(second);
    let b = cell.swap(first);
    unsafe {
        assert_eq!(a(&[1, 2]), 2);
        assert_eq!(b(&[1, 2]), 1);
    }
}
