//! The image's exception-table records, read for a COMDAT a patch keeps.
use bald_pe_incr_image::image::Image;
use bald_pe_incr_place::place::Unwind;
use bald_pe_incr_state::state::State;

pub struct Records<'i, 'a> {
    image: &'i Image<'a>,
    arm64: bool,
    /// The table's file offset and length in bytes.
    table: Option<(usize, usize)>,
    /// Each output's (RVA, file offset, initialized bytes).
    outputs: Vec<(u64, u64, u64)>,
}

impl<'i, 'a> Records<'i, 'a> {
    pub fn new(state: &State, image: &'i Image<'a>) -> Self {
        Records {
            image,
            arm64: state.arm64(),
            table: state.pdata.map(|(out, used)| (state.outputs[out as usize].file_off as usize, used as usize)),
            outputs: {
                let stored = state.outputs.iter().filter(|o| o.raw != 0);
                let mut outputs: Vec<_> = stored.map(|o| (o.rva, o.file_off, o.raw)).collect();
                outputs.sort_unstable();
                outputs
            },
        }
    }

    fn word(&self, rva: u64) -> Option<u32> {
        let last = self.outputs.partition_point(|&(base, ..)| base <= rva).checked_sub(1)?;
        let (base, file, _) = Some(self.outputs[last]).filter(|&(base, _, raw)| rva < base + raw)?;
        self.image.read_u32(usize::try_from(file + (rva - base)).ok()?)
    }

    /// Where the function of row `i` starts.
    fn begin(&self, at: usize, size: usize, i: usize) -> Option<u64> {
        Some(u64::from(self.image.read_u32(at + i * size)?))
    }

    /// The first of `count` rows that starts at `start` or later.
    fn first(&self, at: usize, size: usize, count: usize, start: u64) -> Option<usize> {
        let (mut low, mut high) = (0, count);
        while low < high {
            let mid = (low + high) / 2;
            if self.begin(at, size, mid)? < start { low = mid + 1 } else { high = mid }
        }
        Some(low)
    }

    /// The record of a row that starts at `begin` and whose last word is `last`.
    fn record(&self, begin: u64, last: u32) -> Option<Unwind> {
        if self.arm64 {
            // Packed unwind data has no record of its own; full data's
            // X bit marks exception data after it.
            if last & 3 != 0 {
                return Some(Unwind { begin, data: None, alone: true });
            }
            let alone = self.word(u64::from(last))? & (1 << 20) == 0;
            Some(Unwind { begin, data: Some(u64::from(last)), alone })
        } else {
            // UNWIND_INFO's flags: handlers and chained info.
            let alone = self.word(u64::from(last))? & 0xf8 == 0;
            Some(Unwind { begin, data: Some(u64::from(last)), alone })
        }
    }

    /// The records of functions starting in `start..end`.
    pub fn within(&self, start: u64, end: u64) -> Option<Vec<Unwind>> {
        let Some((at, used)) = self.table else { return Some(Vec::new()) };
        let size = if self.arm64 { 8 } else { 12 };
        let count = used / size;
        let mut records = Vec::new();
        for i in self.first(at, size, count, start)?..count {
            let begin = self.begin(at, size, i)?;
            if begin >= end {
                break;
            }
            let last = self.image.read_u32(at + i * size + size - 4)?;
            records.push(self.record(begin, last)?);
        }
        Some(records)
    }
}
