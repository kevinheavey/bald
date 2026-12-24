//! Answers that hold for a whole layout pass, each found when first sought.
use std::cell::{OnceCell, RefCell};

#[derive(Default)]
pub struct PassIndex {
    /// Where each output's plan is among the plans.
    pub plans: OnceCell<Vec<u32>>,
    stripped: RefCell<Vec<Option<bool>>>,
    /// The commands whose region an orphan after them may continue: for a
    /// walk that knows the outputs, and for one that does not.
    pub hosts: [OnceCell<Vec<usize>>; 2],
    /// Whether an `OVERWRITE_SECTIONS` description names a region.
    pub overwrite_regions: OnceCell<bool>,
}
impl PassIndex {
    /// Whether the empty `section` is stripped, as `ask` first said: each
    /// assignment in a body asks, and the answer is a walk over the body.
    pub fn stripped(&self, section: usize, ask: impl FnOnce() -> bool) -> bool {
        if let Some(&Some(known)) = self.stripped.borrow().get(section) {
            return known;
        }
        let answer = ask();
        let mut stripped = self.stripped.borrow_mut();
        if stripped.len() <= section {
            stripped.resize(section + 1, None);
        }
        stripped[section] = Some(answer);
        answer
    }
}
