//! The counters a link's record of refused patches keeps: refusals in a
//! row and the links not to try after them, retry phases, and the objects
//! whose edits reached too far.

/// The links not to try after `refused` refusals in a row: none before
/// the third.
pub fn pause(refused: u32) -> u32 {
    match refused {
        0..=2 => 0,
        refused => 4 << (refused - 3).min(4),
    }
}

/// The refusals in a row from which the links not tried rest: 16 links or
/// more. The link that starts to rest, and the one that keeps a patch's
/// records again, cannot use what the link before it kept of its layout:
/// each took mold 70 to 100 ms more on eight cores, where a resting link
/// saves 20 to 50. Four or eight links are too few to win that back.
pub const RESTED: u32 = 5;

/// Refusals in a row, links not to try, and whether the last was a first
/// for what its edit is (kept in bit 31): only a second such one rests.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RefusalBackoff {
    refused: u32,
    skip: u32,
    foreseen: bool,
}
const FORESEEN: u32 = 1 << 31;
impl RefusalBackoff {
    pub fn decode(word: u32, skip: u32) -> Self {
        let (refused, foreseen) = (word & !FORESEEN, word & FORESEEN != 0);
        if skip <= pause(refused) && !(foreseen && skip != 0) {
            Self { refused, skip, foreseen }
        } else {
            Self::default()
        }
    }
    pub fn words(self) -> (u32, u32) {
        (self.refused, self.skip)
    }
    pub fn word(self) -> u32 {
        self.refused | u32::from(self.foreseen) << 31
    }
    pub fn advance(&mut self) -> Option<Self> {
        self.skip = self.skip.checked_sub(1)?;
        Some(*self)
    }
    pub fn reject(&mut self, foreseen: bool, twice: bool) {
        let refused = self.refused.saturating_add(1).min(!FORESEEN);
        let first = foreseen && !self.foreseen && refused < RESTED;
        let floor = if foreseen && self.foreseen {
            RESTED
        } else if twice {
            3
        } else {
            0
        };
        let skip = if first { 0 } else { pause(refused.max(floor)) };
        *self = Self { refused: refused.max(floor), skip, foreseen: first };
    }
}

const PERIOD: u32 = 32;
#[derive(Default)]
pub struct RetryPhase(u32);
impl RetryPhase {
    pub fn decode(word: u32) -> Self {
        Self(if word < PERIOD { word } else { 0 })
    }
    pub fn word(&self) -> u32 {
        self.0
    }
    pub fn tick(&mut self) -> bool {
        self.0 = (self.0 + 1) % PERIOD;
        self.0 == 0
    }
}

#[derive(Default, Copy, Clone)]
pub struct RemainingEdits(u32);
impl RemainingEdits {
    pub const FULL: Self = Self(PERIOD);
    pub fn decode(word: u32) -> Self {
        Self(if word <= PERIOD { word } else { 0 })
    }
    pub fn word(self) -> u32 {
        self.0
    }
    pub fn tick(&mut self) -> bool {
        let Some(left) = self.0.checked_sub(1) else { return false };
        self.0 = left;
        true
    }
}

/// The most objects an edit remembered for what it reached may change: a
/// record keeps no more entries than this.
pub const GROUP: usize = 32;

/// An object whose edit reached more than a patch lays out sooner than a
/// link, the edits still not to try, and that edit's group: how many
/// objects it changed in bits 0-5, a hash of them in the rest.
#[derive(Clone, Copy)]
pub struct Outgrown {
    pub object: u64,
    pub left: RemainingEdits,
    pub group: u32,
}
impl Outgrown {
    /// The objects of an edit, each by a hash of its key; none past what a
    /// record keeps.
    pub fn group(edited: &[u64]) -> Vec<Self> {
        let mut sorted = edited.to_vec();
        sorted.sort_unstable();
        let hash = sorted
            .iter()
            .fold(0xcbf2_9ce4_8422_2325, |hash: u64, &object| (hash ^ object).wrapping_mul(0x0100_0000_01b3));
        let group = u32::try_from(hash >> 44).unwrap_or(0) << 6 | u32::try_from(edited.len()).unwrap_or(0);
        let kept = (1..=GROUP).contains(&edited.len());
        edited.iter().filter(|_| kept).map(|&object| Self { object, left: RemainingEdits::FULL, group }).collect()
    }
    /// A record from before groups (no count) keeps none.
    pub fn decode(object: u64, word: u32) -> Option<Self> {
        let group = word >> 6;
        (1..=GROUP as u32).contains(&(group & 63)).then(|| Self {
            object,
            left: RemainingEdits::decode(word & 63),
            group,
        })
    }
    pub fn word(self) -> u32 {
        self.left.word() | self.group << 6
    }
    /// Whether `edited` changes every object of this one's group, all of
    /// which `all` still holds: such an edit reaches at least as much.
    pub fn covered(self, all: &[Self], edited: &[u64]) -> bool {
        let members = || all.iter().filter(|other| other.group == self.group);
        self.left.word() != 0
            && members().count() == (self.group & 63) as usize
            && members().all(|other| edited.contains(&other.object))
    }
}
