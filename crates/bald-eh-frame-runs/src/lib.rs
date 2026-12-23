//! How threads share `.eh_frame`: runs of records whose bytes do not overlap.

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
}
