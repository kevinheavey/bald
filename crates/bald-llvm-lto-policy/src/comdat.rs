//! Select rejected IR bodies and isolate private names before LLVM mutation.
use crate::native::File;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub struct Policy {
    rejected: BTreeMap<usize, BTreeSet<Vec<u8>>>,
    preserved: BTreeMap<usize, BTreeSet<Vec<u8>>>,
}
impl Policy {
    pub fn add(&mut self, rejected: &[(usize, Vec<u8>)]) {
        for (module, name) in rejected {
            self.rejected.entry(*module).or_default().insert(name.clone());
        }
    }
    pub fn preserve(&mut self, kept: &[(usize, Vec<u8>)]) {
        for (module, name) in kept {
            self.preserved.entry(*module).or_default().insert(name.clone());
        }
    }
    pub fn modules(&self) -> BTreeSet<usize> {
        self.rejected.keys().copied().collect()
    }
    pub fn annotate(&self, files: &mut [File<'_>]) {
        for (module, file) in files.iter_mut().enumerate() {
            let rejected = self.rejected.get(&module);
            let kept = self.preserved.get(&module);
            for group in &mut file.groups {
                group.flags &= !6;
                if rejected.is_some_and(|groups| groups.contains(group.name.as_ref())) {
                    group.flags |= 2;
                } else if kept.is_some_and(|groups| groups.contains(group.name.as_ref())) {
                    group.flags |= 4;
                }
            }
        }
    }
    /// The name `name` of `group` takes in its place, empty for an ordinary
    /// declaration, or `None` if the group stays.
    pub fn replacement(&self, module: usize, group: &[u8], name: &[u8], local: bool) -> Option<Vec<u8>> {
        if !self.rejected.get(&module).is_some_and(|groups| groups.contains(group)) {
            return None;
        }
        // A discarded private associate must not bind to a same-named local in
        // another input after conversion to a declaration. Preserve raw bytes.
        Some(if local { [format!("__bald_discarded_{module}.").as_bytes(), name].concat() } else { vec![] })
    }
}
