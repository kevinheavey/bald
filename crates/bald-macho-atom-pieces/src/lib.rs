#![forbid(unsafe_code)]

//! Finding the piece of a split Mach-O section that holds an offset.

/// Piece ranges are disjoint and sorted by start after cut-point deduplication.
#[inline]
pub fn find_piece(pieces: &[(u64, u64, usize)], offset: u64) -> Option<&(u64, u64, usize)> {
    let piece = if pieces.len() == 1 {
        &pieces[0]
    } else {
        let after = pieces.partition_point(|&(start, _, _)| start <= offset);
        pieces.get(after.checked_sub(1)?)?
    };
    (offset >= piece.0 && offset < piece.1).then_some(piece)
}

/// As [`find_piece`], trying the piece `near`, which the last search found, and
/// the one after it first: what is looked up often comes in address order.
#[inline]
pub fn find_piece_near<'a>(
    pieces: &'a [(u64, u64, usize)],
    offset: u64,
    near: &mut usize,
) -> Option<&'a (u64, u64, usize)> {
    let at = if holds(pieces, *near, offset) {
        *near
    } else if holds(pieces, *near + 1, offset) {
        *near + 1
    } else {
        pieces.partition_point(|&(start, _, _)| start <= offset).checked_sub(1)?
    };
    *near = at;
    pieces.get(at).filter(|piece| offset < piece.1)
}

#[inline]
fn holds(pieces: &[(u64, u64, usize)], at: usize, offset: u64) -> bool {
    pieces.get(at).is_some_and(|piece| offset >= piece.0 && offset < piece.1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_search_from_the_last_piece_finds_what_a_full_one_does() {
        let pieces = [(0, 8, 2), (8, 8, 5), (8, 16, 0), (20, 24, 1), (24, 90, 3)];
        for from in 0..=pieces.len() {
            for offset in 0..100 {
                let mut near = from;
                assert_eq!(find_piece_near(&pieces, offset, &mut near), find_piece(&pieces, offset));
                assert_eq!(find_piece_near(&pieces, offset, &mut near), find_piece(&pieces, offset));
            }
        }
    }

    #[test]
    fn piece_boundaries_are_half_open() {
        let pieces = [(0, 4, 40), (4, 12, 9), (12, 16, 2)];
        for (offset, index) in [(0, 40), (3, 40), (4, 9), (11, 9), (12, 2), (15, 2)] {
            assert_eq!(find_piece(&pieces, offset).map(|piece| piece.2), Some(index));
        }
        assert_eq!(find_piece(&pieces, 16), None);
        assert_eq!(find_piece(&pieces, u64::MAX), None);
    }

    #[test]
    fn missing_ranges_do_not_match_a_neighbor() {
        let pieces = [(4, 8, 7), (12, 16, 3)];
        for offset in [0, 3, 8, 10, 11, 16] {
            assert_eq!(find_piece(&pieces, offset), None);
        }
        assert_eq!(find_piece(&pieces, 4), Some(&pieces[0]));
        assert_eq!(find_piece(&pieces, 15), Some(&pieces[1]));
    }

    #[test]
    fn single_and_empty_piece_tables() {
        assert_eq!(find_piece(&[], 0), None);
        assert_eq!(find_piece(&[(0, 0, 3)], 0), None);
        let pieces = [(4, 8, 3)];
        assert_eq!(find_piece(&pieces, 3), None);
        assert_eq!(find_piece(&pieces, 4), Some(&pieces[0]));
        assert_eq!(find_piece(&pieces, 7), Some(&pieces[0]));
        assert_eq!(find_piece(&pieces, 8), None);
    }
}
