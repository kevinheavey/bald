//! Nearby relocations usually read the same part of the old output.
//! No writes reach it until the patch is complete.
const WINDOW: usize = 32 << 10;

pub(super) struct Window<'a> {
    file: &'a std::fs::File,
    size: u64,
    start: u64,
    bytes: Vec<u8>,
}

impl<'a> Window<'a> {
    pub(super) fn new(file: &'a std::fs::File, size: u64) -> Self {
        Self { file, size, start: 0, bytes: Vec::new() }
    }

    pub(super) fn read(&mut self, at: u64, len: usize) -> Result<&[u8], String> {
        let end = at
            .checked_add(len as u64)
            .filter(|&end| end <= self.size)
            .ok_or("a recorded field lies outside the output")?;
        if at < self.start || end > self.start + self.bytes.len() as u64 {
            self.start = at;
            let nearby = (self.size - at).min(WINDOW as u64) as usize;
            self.bytes.resize(nearby.max(len), 0);
            bald_input_cache_io::read_exact_at(self.file, &mut self.bytes, at)
                .map_err(|_| String::from("the output cannot be read"))?;
        }
        let offset = (at - self.start) as usize;
        Ok(&self.bytes[offset..offset + len])
    }

    /// Avoid reading a whole large function just to compare it.
    pub(super) fn differs(&mut self, at: u64, body: &[u8]) -> Result<bool, String> {
        Ok(body.len() > WINDOW || self.read(at, body.len())? != body)
    }
}

#[cfg(test)]
mod tests {
    use super::{WINDOW, Window};
    use std::io::Write as _;

    #[test]
    fn old_fields_are_bounded_by_the_file_and_can_cross_windows() {
        let mut file = tempfile::tempfile().unwrap();
        let data: Vec<_> = (0..2 * WINDOW + 3).map(|i| (i % 251) as u8).collect();
        file.write_all(&data).unwrap();
        let mut view = Window::new(&file, data.len() as u64);
        for (at, len) in [(0, 5), (10, 4), (WINDOW - 1, 10), (2 * WINDOW, 3), (6, WINDOW + 1), (2, 8)] {
            assert_eq!(view.read(at as u64, len).unwrap(), &data[at..at + len]);
        }
        assert!(view.read(u64::MAX - 2, 5).is_err());
        assert!(view.read(data.len() as u64, 1).is_err());
        assert!(!view.differs(1, &data[1..7]).unwrap());
        assert!(view.differs(1, b"change").unwrap());
    }
}
