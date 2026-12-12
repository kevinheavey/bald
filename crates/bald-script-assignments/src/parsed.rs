//! Provenance collected during an existing parser or renumbering walk.
use bald_script_expr::{Assign, AssignId};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::hash_map::Entry;

#[derive(Default)]
pub struct Parsed(State);
#[derive(Default)]
enum State {
    #[default]
    Empty,
    Tracking(FxHashMap<Box<[u8]>, Option<AssignId>>),
    Rebuild,
}

impl Parsed {
    /// Ordinary scripts allocate nothing, including reserved user names.
    #[inline(always)]
    pub fn observe(&mut self, assignment: &Assign) {
        if assignment.overlay_boundary {
            self.generated(assignment);
        } else {
            self.user(assignment);
        }
    }

    #[inline(always)]
    pub fn user(&mut self, assignment: &Assign) {
        let name = assignment.name.as_bytes();
        if name.first() == Some(&b'_') && name.starts_with(b"__load_") {
            self.reserved_user(name);
        }
    }

    #[cold]
    fn reserved_user(&mut self, name: &[u8]) {
        if let State::Tracking(generated) = &mut self.0 {
            generated.insert(name.into(), None);
        } else {
            // An earlier user name may collide with a future generated name.
            // Leave that rare script to the general immutable-AST rebuild.
            self.0 = State::Rebuild;
        }
    }

    #[cold]
    pub fn generated(&mut self, assignment: &Assign) {
        let name = assignment.name.as_bytes();
        if !name.starts_with(b"__load_") {
            self.0 = State::Rebuild;
        } else {
            if matches!(self.0, State::Empty) {
                self.0 = State::Tracking(FxHashMap::default());
            }
            let State::Tracking(generated) = &mut self.0 else {
                return;
            };
            match generated.entry(name.into()) {
                Entry::Vacant(slot) => {
                    slot.insert(Some(assignment.id));
                }
                Entry::Occupied(mut slot) => {
                    if slot.get().is_some() {
                        slot.insert(Some(assignment.id));
                    }
                }
            }
        }
    }

    pub(crate) fn finish(self) -> Option<FxHashSet<AssignId>> {
        let State::Tracking(generated) = self.0 else {
            return None;
        };
        Some(generated.into_values().flatten().collect())
    }
}
