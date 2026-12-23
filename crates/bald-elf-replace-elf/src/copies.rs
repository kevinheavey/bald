use std::io;
use std::ops::Range;

use crate::{ImageCopy, Writes};

/// File copies prepared against the old image, before resizing or modifying its inode.
pub struct Copies {
    length: usize,
    moves: Vec<(Source, Range<usize>)>,
}

enum Source {
    Mapped(Range<usize>),
    Saved(Vec<u8>),
}

fn within(at: u64, size: u64, limit: usize) -> Option<Range<usize>> {
    let end = usize::try_from(at.checked_add(size)?).ok()?;
    (end <= limit).then_some(at as usize..end)
}

// Read directly from the resized mapping only if every source byte survives
// and no preceding destination could have changed it.
fn needs_original(
    src: &Range<usize>,
    length: usize,
    first: usize,
    last: usize,
    moves: &[(Source, Range<usize>)],
) -> bool {
    src.end > length
        || (src.start < last
            && first < src.end
            && moves.iter().any(|(_, prior)| src.start < prior.end && prior.start < src.end))
}

impl Writes {
    pub fn prepare_copies(&self, original: &[u8], output_len: u64) -> io::Result<Copies> {
        let length = usize::try_from(output_len).map_err(io::Error::other)?;
        Copies::plan(&self.copies, original, length).map_err(io::Error::other)
    }
}

impl Copies {
    fn plan(copies: &[ImageCopy], original: &[u8], length: usize) -> Result<Self, &'static str> {
        let mut moves = Vec::with_capacity(copies.len());
        // Most kept sections move to space appended after the original sources.
        // Only look at individual destinations if the source meets their extent.
        let mut first = usize::MAX;
        let mut last = 0;
        for copy in copies {
            let (from, to, size) = (copy.from.0, copy.to.0, copy.length);
            let src = within(from, size, original.len()).ok_or("copy outside old image")?;
            let dst = within(to, size, length).ok_or("copy outside new image")?;
            let source = if needs_original(&src, length, first, last, &moves) {
                Source::Saved(original[src].to_vec())
            } else if from == to {
                continue;
            } else {
                Source::Mapped(src)
            };
            first = first.min(dst.start);
            last = last.max(dst.end);
            moves.push((source, dst));
        }
        Ok(Self { length, moves })
    }

    /// Apply to the same image after resize. Record touched ranges for the build-ID ledger.
    pub fn store_in(self, file: &mut [u8], dirty: &mut Vec<Range<usize>>) -> io::Result<()> {
        self.store(file, dirty).map_err(io::Error::other)
    }

    fn store(self, file: &mut [u8], dirty: &mut Vec<Range<usize>>) -> Result<(), &'static str> {
        if file.len() != self.length {
            return Err("copy plan and output lengths differ");
        }
        for (source, dst) in self.moves {
            match source {
                Source::Mapped(src) => file.copy_within(src, dst.start),
                Source::Saved(bytes) => file[dst.clone()].copy_from_slice(&bytes),
            }
            dirty.push(dst);
        }
        Ok(())
    }
}
