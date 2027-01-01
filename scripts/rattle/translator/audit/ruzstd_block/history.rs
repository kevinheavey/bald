// Preinitialize even spare bytes. No fixture needs growth.
impl DecodeBuffer {
    pub(super) fn prepare_blocks(&mut self, cap: usize, head: usize) {
        self.buffer = RingBuffer::from_fixture(alloc::vec![0xa5; cap], head, head);
    }

    pub(super) fn after_block(&self, cap: usize, out: &mut Vec<u8>) {
        let (tail, raw) = self.buffer.snapshot(cap);
        out.extend_from_slice(&self.total_output_counter.to_le_bytes());
        out.extend_from_slice(&(tail as u32).to_le_bytes());
        out.extend_from_slice(&(self.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.hash.finish().to_le_bytes());
        out.extend_from_slice(raw);
    }
}
