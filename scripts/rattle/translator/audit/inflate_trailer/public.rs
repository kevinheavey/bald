impl Inflate {
    pub fn record_tail(&mut self, log: &mut Vec<u8>) {
        crate::inflate::trailer_snapshot(self.stream(), log);
    }
}
