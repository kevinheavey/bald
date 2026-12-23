//! The rounds of planning and laying out again, played on the offsets of one
//! output section's code.

use bald_input_types::InputSectionId;

/// The bytes of a `jmp rel32`.
const JUMP: u64 = 5;

/// One input section, as the layout without deletions places it.
pub struct Block {
    pub id: InputSectionId,
    pub offset: u64,
    pub size: u64,
    pub align: u64,
    pub tail: Option<Tail>,
}

/// The jump that ends a section and the conditional jump before it. A target
/// outside this output section is None.
pub struct Tail {
    pub start: u64,
    pub jump: Option<Place>,
    pub cond: Option<Option<Place>>,
}

/// An offset in the input section `block`, plus an addend that deletions do
/// not change.
pub struct Place {
    pub block: usize,
    pub offset: u64,
    pub addend: i64,
}

impl Place {
    /// Its address when its section starts at `start` and is whole.
    pub fn address(&self, start: u64) -> u64 {
        start.wrapping_add(self.offset).wrapping_add_signed(self.addend)
    }
}

/// Which of `blocks`, in offset order, lose their last jump once a round
/// changes nothing. `first` is what the first round deletes. None if the
/// rounds repeat, or if these offsets do not tell what a round would do: the
/// caller then lays out after each one.
pub fn settle(blocks: &[Block], first: &[bool]) -> Option<Vec<bool>> {
    // Of the sections at one offset, only the last placed has any bytes.
    let mut order: Vec<_> = (0..blocks.len()).collect();
    order.sort_by_key(|&at| (blocks[at].offset, blocks[at].size != 0));
    let mut starts = vec![0; blocks.len()];
    let mut deleted = vec![false; blocks.len()];
    let mut planned = deleted.clone();
    let mut sorted = Vec::with_capacity(blocks.len());
    // Brent's cycle detection: an earlier round, renewed at powers of two.
    let mut earlier = deleted.clone();
    for round in 1usize.. {
        let mut end = 0u64;
        for &at in &order {
            let block = &blocks[at];
            starts[at] = end.checked_next_multiple_of(block.align)?;
            end = starts[at].checked_add(block.size)? - if deleted[at] { JUMP } else { 0 };
        }
        if round == 1 && blocks.iter().zip(&starts).any(|(block, &start)| block.offset != start) {
            return None;
        }
        sorted.clear();
        sorted.extend(order.iter().map(|&at| (starts[at], blocks[at].id, at)));
        // As the plan orders the sections a round leaves at one offset.
        sorted.sort_unstable();
        planned.fill(false);
        for pair in sorted.windows(2) {
            let (next, at) = (pair[1].0, pair[0].2);
            let Some(tail) = &blocks[at].tail else { continue };
            let is_next = |place: &Option<Place>| match place {
                // The output section that follows may start here.
                None => (next != end).then_some(false),
                Some(place) => {
                    let gone = deleted[place.block]
                        && blocks[place.block].tail.as_ref().is_some_and(|tail| place.offset >= tail.start + JUMP);
                    let start = starts[place.block].wrapping_sub(if gone { JUMP } else { 0 });
                    Some(place.address(start) == next)
                }
            };
            planned[at] = is_next(&tail.jump)?;
            if let Some(cond) = &tail.cond {
                planned[at] |= is_next(cond)?;
            }
        }
        if round == 1 && planned != first {
            return None;
        }
        if planned == deleted {
            return Some(deleted);
        }
        if planned == earlier {
            return None;
        }
        if round.is_power_of_two() {
            earlier.clone_from(&planned);
        }
        std::mem::swap(&mut planned, &mut deleted);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{Block, JUMP, Place, Tail, settle};
    use bald_input_types::InputSectionId;

    /// Sections of `(align, bytes before the jump, target)`, then one of
    /// `last` alignment without a jump.
    fn blocks(jumps: &[(u64, u64, usize)], last: u64) -> Vec<Block> {
        let mut end = 0u64;
        let sizes = jumps.iter().map(|&(align, start, to)| (align, start + JUMP, Some((start, to))));
        sizes
            .chain([(last, 16, None)])
            .enumerate()
            .map(|(at, (align, size, jump))| {
                let offset = end.next_multiple_of(align);
                end = offset + size;
                let place = |block| Some(Place { block, offset: 0, addend: 0 });
                let tail = jump.map(|(start, to)| Tail { start, jump: place(to), cond: None });
                Block { id: InputSectionId::from_usize_unchecked(0, at), offset, size, align, tail }
            })
            .collect()
    }

    /// What the first round deletes: jumps to the very next section.
    fn settled(jumps: &[(u64, u64, usize)], last: u64) -> Option<Vec<bool>> {
        let blocks = blocks(jumps, last);
        let next = |at: usize| blocks[jumps[at].2].offset == blocks[at + 1].offset;
        let first: Vec<_> = (0..jumps.len()).map(next).chain([false]).collect();
        settle(&blocks, &first)
    }

    #[test]
    fn a_run_of_jumps_to_one_place_empties() {
        let n = 2000;
        let mut run = vec![(1, 0, n); n];
        assert_eq!(settled(&run, 1), Some([vec![true; n], vec![false]].concat()));
        // Code in the way keeps every jump before it.
        run[n / 2].1 = 3;
        run[n / 2].2 = 0;
        let kept = |at| at > n / 2 && at < n;
        assert_eq!(settled(&run, 1), Some((0..=n).map(kept).collect()));
    }

    #[test]
    fn padding_keeps_a_jump_or_never_settles() {
        // 1 + 5 and 6 + 5 bytes, then padding to 16: the first jump stays.
        assert_eq!(settled(&[(1, 1, 2), (1, 0, 2)], 16), Some(vec![false, true, false]));
        // At 11 + 5 the emptied section meets its target, until the first
        // jump goes and padding parts them again.
        assert_eq!(settled(&[(1, 11, 2), (1, 0, 2)], 16), None);
    }

    #[test]
    fn offsets_that_do_not_match_are_refused() {
        let mut run = blocks(&[(1, 0, 2), (1, 0, 2)], 1);
        run[2].offset += 1;
        assert_eq!(settle(&run, &[false, true, false]), None);
    }
}
