// Fixture helpers appended to the two private source copies. Initialize
// the entire allocation before inspecting even its unused bytes.
impl RingBuffer {
    pub(super) fn from_fixture(bytes: alloc::vec::Vec<u8>, head: usize, tail: usize) -> Self {
        let cap = bytes.len();
        assert!(head < cap && tail < cap);
        let layout = Layout::array::<u8>(cap).unwrap();
        let buf = NonNull::new(unsafe { alloc(layout) }).unwrap();
        unsafe { buf.as_ptr().copy_from_nonoverlapping(bytes.as_ptr(), cap) };
        Self { buf, cap, head, tail }
    }

    pub(super) fn snapshot(&self, capacity: usize) -> (usize, &[u8]) {
        assert_eq!(self.cap, capacity);
        (self.tail, unsafe { slice::from_raw_parts(self.buf.as_ptr(), self.cap) })
    }
}
