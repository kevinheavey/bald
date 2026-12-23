//! Offsets of inputs that follow each other in an output section.
use crate::Pow2Alignment;

/// Offset of an input (or a packed chunk) and the following section cursor.
#[inline]
pub fn place(cursor: u64, align: Pow2Alignment, advance: u64) -> Result<(u64, u64), &'static str> {
    let offset = align.checked_align_up(cursor).ok_or("output section alignment overflows u64")?;
    let end = offset.checked_add(advance).ok_or("output section size overflows u64")?;
    Ok((offset, end))
}

/// Put inputs one after another from offset 0. Each holds how far it
/// advances its output section, which its offset replaces, and its alignment.
/// Returns the size of the output section: a new order can need more padding
/// than the inputs had, so that they no longer fit.
pub fn assign(inputs: &mut [(u64, u64)]) -> Result<u64, &'static str> {
    let mut size = 0;
    for input in inputs {
        let align = Pow2Alignment::new(input.1).ok_or("section alignment is not a power of two")?;
        let (offset, end) = place(size, align, input.0)?;
        input.0 = offset;
        size = end;
    }
    Ok(size)
}

#[cfg(test)]
mod tests {
    use super::{Pow2Alignment, assign, place};

    #[test]
    fn placement_checks_padding_and_size_separately() {
        let align = Pow2Alignment::new(8).unwrap();
        assert_eq!(place(3, align, 0), Ok((8, 8)));
        assert_eq!(place(8, align, 13), Ok((8, 21)));
        assert_eq!(place(u64::MAX - 7, align, 7), Ok((u64::MAX - 7, u64::MAX)));
        assert_eq!(place(u64::MAX - 6, align, 0), Err("output section alignment overflows u64"));
        assert_eq!(place(u64::MAX - 7, align, 8), Err("output section size overflows u64"));
    }

    #[test]
    fn inputs_follow_each_other() {
        let mut inputs = [(3, 1), (0, 8), (5, 4), (1, 1)];
        assert_eq!(assign(&mut inputs), Ok(14));
        assert_eq!(inputs, [(0, 1), (8, 8), (8, 4), (13, 1)]);
        assert_eq!(assign(&mut []), Ok(0));
        assert!(assign(&mut [(1, 3)]).is_err());
    }

    #[test]
    fn an_order_that_needs_more_padding_can_overflow() {
        assert_eq!(assign(&mut [(4, 64), (u64::MAX - 15, 1)]), Ok(u64::MAX - 11));
        assert!(assign(&mut [(u64::MAX - 15, 1), (4, 64)]).is_err());
    }
}
