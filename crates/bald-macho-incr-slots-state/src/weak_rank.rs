//! What a global's flags say of its weak copies.

/// A weak copy of it is unlike the others, so one that is not the first may
/// have won.
pub const UNLIKE: u32 = 1024;
/// No copy that won has a known rank.
pub const UNRANKED: u32 = 0xff << RANK;
/// How good the weak copy that won is, in the upper bits: the least is the
/// best.
const RANK: u32 = 16;

pub const fn with(flags: u32, rank: u8) -> u32 {
    flags & !UNRANKED | (rank as u32) << RANK
}

/// The rank of the weak copy that won, if it is known.
pub fn get(flags: u32) -> Option<u8> {
    Some((flags >> RANK) as u8).filter(|&rank| rank != u8::MAX)
}
