use super::{RESTED, pause};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RefusalBackoff {
    refused: u32,
    skip: u32,
}
impl RefusalBackoff {
    pub(super) fn decode(refused: u32, skip: u32) -> Self {
        if skip <= pause(refused) { Self { refused, skip } } else { Self::default() }
    }
    pub(super) fn words(self) -> (u32, u32) {
        (self.refused, self.skip)
    }
    pub(super) fn advance(&mut self) -> Option<Self> {
        self.skip = self.skip.checked_sub(1)?;
        Some(*self)
    }
    pub(super) fn reject(&mut self, foreseen: bool, twice: bool) {
        let refused = self.refused.saturating_add(1);
        let confirm = foreseen && refused < RESTED;
        self.refused = refused.max(if confirm {
            RESTED - 1
        } else if twice {
            3
        } else {
            0
        });
        self.skip = if confirm { 0 } else { pause(self.refused) };
    }
}

const PERIOD: u32 = 32;
#[derive(Default)]
pub(super) struct RetryPhase(u32);
impl RetryPhase {
    pub(super) fn decode(word: u32) -> Self {
        Self(if word < PERIOD { word } else { 0 })
    }
    pub(super) fn word(&self) -> u32 {
        self.0
    }
    pub(super) fn tick(&mut self) -> bool {
        self.0 = (self.0 + 1) % PERIOD;
        self.0 == 0
    }
}

#[derive(Default, Copy, Clone)]
pub(super) struct RemainingEdits(u32);
impl RemainingEdits {
    pub(super) const FULL: Self = Self(PERIOD);
    pub(super) fn decode(word: u32) -> Self {
        Self(if word <= PERIOD { word } else { 0 })
    }
    pub(super) fn word(self) -> u32 {
        self.0
    }
    pub(super) fn tick(&mut self) -> bool {
        let Some(left) = self.0.checked_sub(1) else { return false };
        self.0 = left;
        true
    }
}

/// The most objects an edit remembered for what it reached may change: a
/// record keeps no more entries than this.
pub(super) const GROUP: usize = 32;

/// An object whose edit reached more than a patch lays out sooner than a
/// link, the edits still not to try, and that edit's group: how many
/// objects it changed in bits 0-5, a hash of them in the rest.
#[derive(Clone, Copy)]
pub(super) struct Outgrown {
    pub(super) object: u64,
    pub(super) left: RemainingEdits,
    pub(super) group: u32,
}
impl Outgrown {
    /// The objects of an edit, each by a hash of its key; none past what a
    /// record keeps.
    pub(super) fn group(edited: &[u64]) -> Vec<Self> {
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
    pub(super) fn decode(object: u64, word: u32) -> Option<Self> {
        let group = word >> 6;
        (1..=GROUP as u32).contains(&(group & 63)).then(|| Self {
            object,
            left: RemainingEdits::decode(word & 63),
            group,
        })
    }
    pub(super) fn word(self) -> u32 {
        self.left.word() | self.group << 6
    }
    /// Whether `edited` changes every object of this one's group, all of
    /// which `all` still holds: such an edit reaches at least as much.
    pub(super) fn covered(self, all: &[Self], edited: &[u64]) -> bool {
        let members = || all.iter().filter(|other| other.group == self.group);
        self.left.word() != 0
            && members().count() == (self.group & 63) as usize
            && members().all(|other| edited.contains(&other.object))
    }
}
