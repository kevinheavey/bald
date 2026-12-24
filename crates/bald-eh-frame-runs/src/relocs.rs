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
}
