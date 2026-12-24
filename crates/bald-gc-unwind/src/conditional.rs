//! The fixpoint over the conditional edges of a link.

use super::chase::{Rounds, Waiting, chase_waiting, follow_shared, settle};
use super::{ArmedFdeGroup, Marks, expand_live_dependents};
use bald_input_types::InputSectionId;

/// Marks that several threads can extend at once.
pub trait Passes: Marks {
    /// [`super::chase::follow_group`] for each of these groups, in any order.
    /// Returns what that newly marks.
    fn follow_groups(&mut self, groups: &[ArmedFdeGroup]) -> Vec<InputSectionId>;
    /// Follow the ordinary edges of these sections, and of what that marks.
    fn drain(&mut self, worklist: Vec<InputSectionId>);
    /// [`super::chase::waiting_records`] of each of these groups, sorted.
    fn waiting(&self, groups: &[ArmedFdeGroup]) -> Vec<Waiting>;
}

struct Conditional<'a, M> {
    marks: M,
    groups: &'a [ArmedFdeGroup],
    /// How many groups come before the `__start_`/`__stop_` one.
    shared: usize,
    /// See [`chase_waiting`].
    done: Vec<bool>,
    /// What the last pass marked and did not follow.
    worklist: Vec<InputSectionId>,
}

/// Apply the conditional edges and re-drain until nothing changes. All
/// ordinary edges of the marked sections are followed already. The groups
/// from `shared` on are the `__start_`/`__stop_` one, if there is one.
/// Returns the marks.
pub fn fixpoint<M: Passes>(marks: M, groups: &[ArmedFdeGroup], shared: usize) -> M {
    let done = if shared < groups.len() { vec![false; groups[shared].lsdas.len()] } else { Vec::new() };
    let mut rounds = Conditional { marks, groups, shared, done, worklist: Vec::new() };
    settle(&mut rounds);
    rounds.marks
}

impl<M: Passes> Rounds for Conditional<'_, M> {
    fn pass(&mut self) -> bool {
        // Expanding what one group marks at once saves a drain.
        let (mut found, activated) = if self.shared == 1 {
            expand_live_dependents(&self.groups[0], &mut self.marks)
        } else {
            (self.marks.follow_groups(&self.groups[..self.shared]), false)
        };
        if self.shared < self.groups.len() {
            follow_shared(&self.groups[self.shared], &mut self.done, &mut found, &mut self.marks);
        }
        let changed = activated || !found.is_empty();
        self.worklist = found;
        changed
    }

    fn drain(&mut self) {
        self.marks.drain(std::mem::take(&mut self.worklist));
    }

    /// Visit each record once more: the edges still waiting are looked up as
    /// their functions come alive.
    #[cold]
    fn finish(&mut self) {
        let waiting = self.marks.waiting(self.groups);
        let mut worklist = self.marks.follow_groups(&self.groups[..self.shared]);
        if self.shared < self.groups.len() {
            follow_shared(&self.groups[self.shared], &mut self.done, &mut worklist, &mut self.marks);
        }
        chase_waiting(self.groups, self.shared, &waiting, &mut self.done, &mut worklist, &mut self.marks);
    }
}
