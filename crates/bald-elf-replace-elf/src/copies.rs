use std::io;
use std::ops::Range;

use crate::Writes;

/// File copies prepared against the old image, before resizing or modifying its inode.
pub struct Copies {
    length: usize,
    moves: Vec<(Source, Range<usize>)>,
}

enum Source {
    Mapped(Range<usize>),
    Saved(Box<[u8]>),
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
        let mut plan = Copies { length, moves: Vec::with_capacity(self.copies.len()) };
        // Most kept sections move to space appended after the original sources.
        // Only look at individual destinations if the source meets their extent.
        let mut first = usize::MAX;
        let mut last = 0;
        for copy in &self.copies {
            let (from, to, size) = (copy.from.0, copy.to.0, copy.length);
            let src = within(from, size, original.len()).ok_or_else(|| io::Error::other("copy outside old image"))?;
            let dst = within(to, size, length).ok_or_else(|| io::Error::other("copy outside new image"))?;
            let source = if needs_original(&src, length, first, last, &plan.moves) {
                Source::Saved(original[src].into())
            } else if from == to {
                continue;
            } else {
                Source::Mapped(src)
            };
            first = first.min(dst.start);
            last = last.max(dst.end);
            plan.moves.push((source, dst));
        }
        Ok(plan)
    }
}

impl Copies {
    /// Apply to the same image after resize. Record touched ranges for the build-ID ledger.
    pub fn store_in(self, file: &mut [u8], dirty: &mut Vec<Range<usize>>) -> io::Result<()> {
        if file.len() != self.length {
            return Err(io::Error::other("copy plan and output lengths differ"));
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

#[cfg(kani)]
#[kani::proof]
fn file_copy_range_admission_agrees_with_wide_endpoints() {
    let (at, size, limit): (u64, u64, usize) = kani::any();
    let end = u128::from(at) + u128::from(size);
    let range = within(at, size, limit);
    assert_eq!(range.is_some(), end <= limit as u128);
    if let Some(ref range) = range {
        assert_eq!(range.start as u64, at);
        assert_eq!(range.end as u128, end);
    }
    kani::cover!(at == u64::MAX && size == 1 && range.is_none(), "wrapped file range rejected");
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(3)]
fn file_copy_preserves_every_still_needed_source_byte() {
    let (a, b, c, d, s, t): (usize, usize, usize, usize, usize, usize) = kani::any();
    kani::assume(a < b && c < d && s < t);
    let moves = [(Source::Mapped(0..0), a..b), (Source::Mapped(0..0), c..d)];
    let length = kani::any();
    let saved = needs_original(&(s..t), length, a.min(c), b.max(d), &moves);
    // Independently ask whether each candidate first common byte belongs to both ranges.
    let common = |lo: usize, hi: usize| (s..t).contains(&s.max(lo)) && (lo..hi).contains(&s.max(lo));
    assert_eq!(saved, t > length || common(a, b) || common(c, d));
    let byte = kani::any();
    kani::assume((s..t).contains(&byte));
    if !saved {
        assert!(byte < length && !(a..b).contains(&byte) && !(c..d).contains(&byte));
    }
    kani::cover!(!saved && b <= s && t <= c, "a source in the gap between destinations stays mapped");
    kani::cover!(
        saved && t <= length && byte == t - 1 && byte == c,
        "the last source byte meets the second destination"
    );
}
