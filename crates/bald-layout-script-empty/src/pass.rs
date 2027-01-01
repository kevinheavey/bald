//! Answers that hold for a whole layout pass, each found when first sought.
use bald_layout_merge_types::OutputSectionId;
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
    described: OnceCell<Vec<Option<OutputSectionId>>>,
    /// For the assignments after each INSERT group's last location-counter command.
    pub insert_keys: OnceCell<bald_layout_insert_contract::bounds::ReplayKeys>,
    /// The outputs' commands, with the outputs' positions in the layout order.
    pub command_places: OnceCell<Vec<(usize, usize)>>,
    /// The outputs by name.
    pub names: crate::names::SectionNames,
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
    /// The nearest section before `section` in `order` that is `described`.
    pub fn described_before(
        &self,
        section: usize,
        order: &[OutputSectionId],
        described: impl Fn(OutputSectionId) -> bool,
    ) -> Option<OutputSectionId> {
        let before = self.described.get_or_init(|| {
            let mut before = vec![None; order.iter().map(|id| id.index() + 1).max().unwrap_or(0)];
            let mut last = None;
            for &id in order {
                before[id.index()] = last;
                if described(id) {
                    last = Some(id);
                }
            }
            before
        });
        before.get(section).copied().flatten()
    }
}
