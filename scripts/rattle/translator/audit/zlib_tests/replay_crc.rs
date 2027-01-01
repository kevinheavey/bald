// A transcript of the actual crc32fast dev dependency, in call order.
// No CRC calculation happens here. The runner requires full consumption.
use std::sync::atomic::{AtomicUsize, Ordering};
static CURSOR: AtomicUsize = AtomicUsize::new(0);

pub struct Hasher {
    seed: u32,
    data: Vec<u8>,
}

impl Hasher {
    pub fn new_with_initial(seed: u32) -> Self {
        Self { seed, data: Vec::new() }
    }

    pub fn update(&mut self, data: &[u8]) {
        self.data.extend_from_slice(data);
    }

    pub fn finalize(self) -> u32 {
        let records = std::fs::read("crc.bin").unwrap();
        let n = self.data.len();
        let pos = CURSOR.fetch_add(12 + n, Ordering::Relaxed);
        let row = &records[pos..pos + 12 + n];
        assert_eq!(row[..4], (n as u32).to_le_bytes());
        assert_eq!(row[4..8], self.seed.to_le_bytes());
        assert_eq!(row[8..8 + n], self.data[..]);
        std::fs::write("checked.bin", ((pos + 12 + n) as u64).to_le_bytes()).unwrap();
        u32::from_le_bytes(row[8 + n..].try_into().unwrap())
    }
}
