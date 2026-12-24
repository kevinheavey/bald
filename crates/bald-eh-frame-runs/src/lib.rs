//! The records of `.eh_frame`: how threads share them, their relocations and their code.

pub mod cies;
pub mod live;
pub mod relocs;
pub mod spans;
pub mod stores;

/// The records of an output `.eh_frame`.
pub trait Records {
    fn count(&self) -> usize;
    /// The offset of a record, and the number of its bytes.
    fn span(&self, record: usize) -> (u64, u64);
}

/// Whether each record ends before the next one starts, and the last within `size`.
#[inline]
pub fn in_order<R: Records>(records: &R, size: u64) -> bool {
    let count = records.count();
    let mut end = 0;
    let mut record = 0;
    while record < count {
        let (start, len) = records.span(record);
        if start < end {
            return false;
        }
        let Some(stop) = start.checked_add(len) else {
            return false;
        };
        end = stop;
        record += 1;
    }
    end <= size
}

/// Consecutive records, up to `last`, with all bytes from `start` to `end`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Run {
    pub last: usize,
    pub start: u64,
    pub end: u64,
}

/// The run of at most `limit` records from `first`, for records [`in_order`].
#[inline]
pub fn run<R: Records>(records: &R, first: usize, limit: usize) -> Run {
    let rest = records.count() - first;
    let last = first + if rest < limit { rest } else { limit };
    let (start, _) = records.span(first);
    let (offset, len) = records.span(last - 1);
    Run { last, start, end: offset + len }
}

/// Writes the bytes of records.
pub trait Render {
    type Error;
    /// Write all bytes of a record.
    fn render(&mut self, record: usize, out: &mut [u8]) -> Result<(), Self::Error>;
    /// Zero the bytes between two records.
    fn clear(gap: &mut [u8]);
}

/// Why [`fill`] stopped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Fault<E> {
    /// A record starts before `out`.
    Before,
    /// A record ends after `out`.
    Beyond,
    Render(E),
}

/// Write the records from `first` up to `last` into `out`, which starts at
/// offset `base` of the section. With `CLEAR`, the records must be [`in_order`],
/// and all other bytes of `out` become zero.
#[inline]
pub fn fill<const CLEAR: bool, R: Records, W: Render>(
    records: &R,
    writer: &mut W,
    first: usize,
    last: usize,
    base: usize,
    out: &mut [u8],
) -> Result<(), Fault<W::Error>> {
    let mut previous = 0;
    let mut record = first;
    while record < last {
        let (start, len) = records.span(record);
        let Some(at) = (start as usize).checked_sub(base) else {
            return Err(Fault::Before);
        };
        if CLEAR && previous < at {
            W::clear(&mut out[previous..at]);
        }
        let Some(end) = at.checked_add(len as usize) else {
            return Err(Fault::Beyond);
        };
        let Some(bytes) = out.get_mut(at..end) else {
            return Err(Fault::Beyond);
        };
        if let Err(error) = writer.render(record, bytes) {
            return Err(Fault::Render(error));
        }
        previous = end;
        record += 1;
    }
    if CLEAR {
        W::clear(&mut out[previous..]);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Records for &[(u64, u64)] {
        fn count(&self) -> usize {
            self.len()
        }
        fn span(&self, record: usize) -> (u64, u64) {
            self[record]
        }
    }

    #[test]
    fn overlaps_and_overruns() {
        for (records, size, expected) in [
            (&[][..], 0, true),
            (&[(0, 24), (24, 32)], 56, true),
            (&[(0, 24), (30, 32)], 62, true),
            (&[(0, 24), (24, 32)], 55, false),
            (&[(0, 24), (23, 32)], 60, false),
            (&[(24, 8), (0, 24)], 60, false),
            (&[(8, u64::MAX)], u64::MAX, false),
        ] {
            assert_eq!(in_order(&records, size), expected, "{records:?} in {size}");
        }
    }

    #[test]
    fn runs_cover_all_records() {
        let records = &[(0, 24), (24, 32), (60, 8), (68, 0), (68, 4)][..];
        assert_eq!(run(&records, 0, 2), Run { last: 2, start: 0, end: 56 });
        assert_eq!(run(&records, 2, 2), Run { last: 4, start: 60, end: 68 });
        assert_eq!(run(&records, 4, 2), Run { last: 5, start: 68, end: 72 });
    }

    /// Fills each record with its number and refuses number 9.
    struct Numbers;
    impl Render for Numbers {
        type Error = usize;
        fn render(&mut self, record: usize, out: &mut [u8]) -> Result<(), usize> {
            if record == 9 {
                return Err(record);
            }
            out.fill(record as u8);
            Ok(())
        }
        fn clear(gap: &mut [u8]) {
            gap.fill(0);
        }
    }

    #[test]
    fn fills_records_and_gaps() {
        let records = &[(0, 2), (2, 1), (5, 2)][..];
        let mut out = [7; 6];
        assert_eq!(fill::<false, _, _>(&records, &mut Numbers, 1, 3, 2, &mut out), Ok(()));
        assert_eq!(out, [1, 7, 7, 2, 2, 7]);
        assert_eq!(fill::<true, _, _>(&records, &mut Numbers, 1, 3, 2, &mut out), Ok(()));
        assert_eq!(out, [1, 0, 0, 2, 2, 0]);
        assert_eq!(fill::<false, _, _>(&records, &mut Numbers, 0, 3, 2, &mut out), Err(Fault::Before));
        assert_eq!(fill::<false, _, _>(&records, &mut Numbers, 1, 3, 2, &mut out[..4]), Err(Fault::Beyond));
        let ten = &[(0, 0); 10][..];
        assert_eq!(fill::<false, _, _>(&ten, &mut Numbers, 0, 10, 0, &mut out), Err(Fault::Render(9)));
    }
}
