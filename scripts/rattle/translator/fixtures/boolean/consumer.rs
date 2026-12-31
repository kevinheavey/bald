use middle::{Direction, Mode as Switch, Transform};

struct Inherit;
impl Inherit {
    const WAY: Direction = Direction::Straight;
}
impl Transform for Inherit {
    const WAY: Direction = Direction::Flipped;
}

struct Override;
impl Transform for Override {
    const WAY: Direction = Direction::Flipped;
    const FLIP: bool = false;
}

struct Other<const B: bool>;
impl<const B: bool> Other<B> {
    fn shuffle(x: u32) -> u32 {
        x
    }
}

#[inline(never)]
pub fn reversed(x: u32) -> u32 {
    generic::<true>(x)
}

#[inline(never)]
pub fn untouched(x: u32) -> u32 {
    generic::<false>(x)
}

#[inline(always)]
pub fn generic<const B: bool>(x: u32) -> u32 {
    Switch::<B>::shuffle(x)
}

pub fn mapped<const B: bool>(x: Option<u32>, y: Result<u32,u8>) -> (u32, u32, Option<u32>) {
    (x.map_or(7,Switch::<B>::shuffle),
     y.map_or_else(|e|u32::from(e),Switch::<B>::shuffle),
     x.map(Switch::<B>::shuffle))
}

pub fn choose<T, const B: bool>(a: T, b: T) -> T {
    Switch::<B>::choose::<T>(a, b)
}

pub fn check<const B: bool>(x: u32) -> bool {
    Other::<B>::shuffle(x) == x
        && Inherit::FLIP
        && matches!(Inherit::WAY, Direction::Straight)
        && !Override::FLIP
        && middle::Backwards::FLIP
        && !middle::Forwards::FLIP
}
