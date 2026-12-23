//! Files made of new bytes and of bodies borrowed from the image.

/// A debug file with large sections borrowed directly from its input.
/// Each span follows the owned bytes up to its offset.
pub struct DebugFile<'a> {
    pub bytes: Vec<u8>,
    pub spans: Vec<(usize, &'a [u8])>,
}

impl DebugFile<'_> {
    /// Each part at its file offset.
    pub fn placed(&self) -> impl Iterator<Item = (u64, &[u8])> {
        self.parts().scan(0, |at, part| {
            let start = *at;
            *at += part.len() as u64;
            Some((start, part))
        })
    }

    /// Headers, alignment padding and section bodies in file order.
    pub fn parts(&self) -> impl Iterator<Item = &[u8]> {
        let mut start = 0;
        self.spans
            .iter()
            .copied()
            .chain(std::iter::once((self.bytes.len(), &[][..])))
            .flat_map(move |(end, body)| {
                let head = &self.bytes[start..end];
                start = end;
                [head, body]
            })
            .filter(|part| !part.is_empty())
    }
}

/// A stripped image with a gap for allocated bytes already at their final offsets.
pub struct SplitUpdate<'a> {
    pub program: DebugFile<'a>,
    pub unchanged: std::ops::Range<usize>,
}

impl SplitUpdate<'_> {
    /// Let go of the image, copying what is borrowed from it.
    pub fn into_owned(self) -> SplitUpdate<'static> {
        let bytes = if self.program.spans.is_empty() {
            self.program.bytes
        } else {
            self.program.parts().collect::<Vec<_>>().concat()
        };
        SplitUpdate { program: DebugFile { bytes, spans: Vec::new() }, unchanged: self.unchanged }
    }

    /// The parts to store, each at its file offset. The last one ends the file.
    pub fn placed(&self) -> impl Iterator<Item = (u64, &[u8])> {
        let (header, gap) = (self.unchanged.start as u64, self.unchanged.len() as u64);
        self.program
            .placed()
            .flat_map(move |(at, part)| {
                // Only the first part, always owned, can span the gap.
                let (before, after) = part.split_at(part.len().min(header.saturating_sub(at) as usize));
                [(at, before), (at + before.len() as u64 + gap, after)]
            })
            .filter(|(_, part)| !part.is_empty())
    }

    /// Update the same file that supplied the image to `split_in_place`.
    pub fn write_program(self, file: &mut std::fs::File) -> std::io::Result<()> {
        use std::io::{Seek, SeekFrom, Write};
        debug_assert!(self.program.spans.is_empty(), "the image's own file would overwrite them");
        let (header, tail) = self.program.bytes.split_at(self.unchanged.start);
        file.rewind()?;
        file.write_all(header)?;
        file.seek(SeekFrom::Start(self.unchanged.end as u64))?;
        file.write_all(tail)?;
        file.set_len(self.unchanged.end as u64 + tail.len() as u64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn placed_parts_step_over_the_unchanged_bytes() {
        let program = DebugFile { bytes: b"headtail".to_vec(), spans: vec![(6, b"BODY"), (8, b"LAST")] };
        let update = SplitUpdate { program, unchanged: 4..100 };
        let placed: Vec<_> = update.placed().collect();
        assert_eq!(placed, [(0, &b"head"[..]), (100, b"ta"), (102, b"BODY"), (106, b"il"), (108, b"LAST")]);
    }
}
