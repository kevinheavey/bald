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
