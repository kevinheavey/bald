use bald_elf_crel::{CompactDecode, CrelTable};
use bald_input_storage::LinkStorage;
use bald_reloc_records::CompactRela;
use std::mem::MaybeUninit;

/// Short explicit tables share their file's allocation. Publish a new
/// range only after decoding the entire table and checking both maxima.
#[derive(Default)]
pub struct ShortRows {
    rows: Vec<CompactRela>,
}

impl ShortRows {
    #[inline(always)]
    pub fn append(&mut self, capacity: usize, symbols: u32, table: CrelTable<'_>, target_size: u64) -> Option<usize> {
        let start = self.rows.len();
        if start >= 1 << 24 {
            return None;
        }
        let mut scratch = [MaybeUninit::uninit(); u8::MAX as usize];
        let out = scratch.get_mut(..table.count())?;
        let CompactDecode::Complete(decoded) = table.compact(out).ok()? else {
            return None;
        };
        if decoded.maximum >= symbols || decoded.largest_offset > target_size {
            return None;
        }
        if start == 0 {
            self.rows.reserve_exact(capacity);
        }
        self.rows.extend_from_slice(decoded.rows);
        Some(start)
    }

    pub fn finish(self, storage: &LinkStorage) -> &[CompactRela] {
        if self.rows.is_empty() {
            return &[];
        }
        storage.copy_slice(&self.rows)
    }
}
