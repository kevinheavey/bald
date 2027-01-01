// In the indexed projection the initialized allocation is already a Vec.
impl RingBuffer {
    pub(super) fn from_fixture(buf: Vec<u8>, head: usize, tail: usize) -> Self {
        let cap = buf.len();
        assert!(head < cap && tail < cap);
        Self { buf, cap, head, tail }
    }

    pub(super) fn snapshot(&self, capacity: usize) -> (usize, &[u8]) {
        assert_eq!(self.cap, capacity);
        (self.tail, self.buf.as_slice())
    }
}
