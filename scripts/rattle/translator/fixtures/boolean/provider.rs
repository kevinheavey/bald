#[derive(Clone, Copy)]
pub enum Direction {
    Straight,
    Flipped,
}

pub trait Transform {
    const WAY: Direction;
    const FLIP: bool = matches!(Self::WAY, Direction::Flipped);

    #[inline(always)]
    fn shuffle(x: u32) -> u32 {
        if Self::FLIP { x.swap_bytes() } else { x }
    }

    #[inline(always)]
    fn choose<T>(a: T, b: T) -> T {
        if Self::FLIP { b } else { a }
    }
}

pub struct Mode<const B: bool>;

impl<const B: bool> Transform for Mode<B> {
    const WAY: Direction = if B { Direction::Flipped } else { Direction::Straight };
}

pub type Backwards = Mode<true>;
pub type Forwards = Mode<false>;
