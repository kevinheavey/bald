//! Which relocations of `.eh_frame` belong to which record.

/// The offsets of a relocation table, in the order of the table.
pub trait Offsets {
    fn count(&self) -> usize;
    fn offset(&self, row: usize) -> u64;
}

/// The end of the rows from `first` on that lie in the record from `start` to
/// `end`. A row out of order stops it, and [`ordered_after`] then finds that row.
#[inline]
pub fn inside<O: Offsets>(rows: &O, first: usize, start: usize, end: usize) -> usize {
    let count = rows.count();
    let (start, size) = (start as u64, (end - start) as u64);
    let mut row = first;
    // Both bounds in one compare.
    while row < count && rows.offset(row).wrapping_sub(start) < size {
        row += 1;
    }
    row
}

/// Whether the rows from `first` on, which no record took, are in order and lie
/// at or after `end`, where the records end.
#[inline]
pub fn ordered_after<O: Offsets>(rows: &O, first: usize, end: usize) -> bool {
    let count = rows.count();
    let mut low = end as u64;
    let mut row = first;
    while row < count {
        let offset = rows.offset(row);
        if offset < low {
            return false;
        }
        low = offset;
        row += 1;
    }
    true
}

/// A place in a table in order of offset, for records written mostly in order.
#[derive(Default)]
pub struct Cursor {
    next: usize,
    /// The end of the last record: the rows before `next` lie below it, and the
    /// others at or after it.
    end: Option<u64>,
}

impl Cursor {
    /// The rows in the record from `start` to `end`. A run can begin midway
    /// through a section or skip dropped records, and records can come in any order.
    #[inline(always)]
    pub fn take<O: Offsets>(&mut self, rows: &O, start: u64, end: u64) -> (usize, usize) {
        let first = match self.end {
            Some(previous) if previous == start => self.next,
            Some(previous) if previous < start => at_or_after(rows, self.next, start),
            Some(_) | None => at_or_after(rows, 0, start),
        };
        let count = rows.count();
        let mut next = first;
        while next < count && rows.offset(next) < end {
            next += 1;
        }
        self.next = next;
        self.end = Some(end);
        (first, next)
    }
}

/// The first row from `from` on that lies at or after `start`.
#[inline]
fn at_or_after<O: Offsets>(rows: &O, from: usize, start: u64) -> usize {
    let mut low = from;
    let mut high = rows.count();
    while low < high {
        let middle = low + (high - low) / 2;
        if rows.offset(middle) < start {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Offsets for &[u64] {
        fn count(&self) -> usize {
            self.len()
        }
        fn offset(&self, row: usize) -> u64 {
            self[row]
        }
    }

    #[test]
    fn records_take_their_own_rows() {
        let rows = &[8, 32, 40, 72][..];
        assert_eq!(inside(&rows, 0, 0, 24), 1);
        assert_eq!(inside(&rows, 1, 24, 64), 3);
        assert_eq!(inside(&rows, 3, 24, 64), 3);
        assert!(ordered_after(&rows, 3, 64));
        assert!(ordered_after(&rows, 4, 80));
        assert!(!ordered_after(&rows, 3, 80));
        assert!(!ordered_after(&&[90, 80][..], 0, 64));
    }

    #[test]
    fn a_cursor_finds_records_in_any_order() {
        let rows = &[8, 32, 40, 72, 100][..];
        let mut cursor = Cursor::default();
        let records = [(24, 64), (64, 80), (96, 120), (0, 24), (24, 64), (120, 130), (0, 0)];
        let taken = records.map(|(start, end)| cursor.take(&rows, start, end));
        assert_eq!(taken, [(1, 3), (3, 4), (4, 5), (0, 1), (1, 3), (5, 5), (0, 0)]);
    }
}
