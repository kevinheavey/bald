//! Group rescan boundaries retain original CLI group identities after deferral.
use crate::RawGroup;
use bald_args_common::Input;
use bald_input_script::{ImplicitScript, ProvidePhase};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub struct GroupEnds {
    ends: BTreeMap<u32, Option<(usize, usize)>>,
    /// Groups whose scripts provide symbols before the default phase: their
    /// provides see the whole group, so they end with it.
    early_provides: BTreeSet<u32>,
}
impl GroupEnds {
    pub fn new(inputs: &[Input<'_>], groups: &[anyhow::Result<RawGroup<'_>>]) -> Self {
        let mut result = Self::default();
        for group in groups.iter().flatten() {
            if let RawGroup::Script(_, _, scripts, _) = group {
                for script in scripts {
                    let early = script.opening_phase == ProvidePhase::BeforeDefault
                        && (!script.provide_positions.is_empty() || script.assignments.iter().any(|a| a.provide));
                    if !early && script.assignments.is_empty() && script.externs.is_empty() && script.sections.is_none()
                    {
                        continue;
                    }
                    let id = inputs.get(script.position.0).map_or(0, |input| input.group);
                    if id != 0 {
                        result.ends.entry(id).or_insert(None);
                        if early {
                            result.early_provides.insert(id);
                        }
                    }
                }
            }
        }
        result
    }
    pub fn before(&mut self, group: u32, at: usize) {
        if self.ends.is_empty() {
            return;
        }
        if let Some(end) = self.ends.get_mut(&group)
            && end.is_none()
        {
            *end = Some((at, at));
        }
    }
    pub fn after(&mut self, group: u32, before: usize, after: usize) {
        if before == after || self.ends.is_empty() {
            return;
        }
        if let Some(end) = self.ends.get_mut(&group) {
            let start = end.map_or(before, |(start, _)| start);
            *end = Some((start, end.map_or(after, |(_, end)| end.max(after))));
        }
    }
    pub fn assign(self, inputs: &[Input<'_>], scripts: &mut [ImplicitScript]) {
        if self.ends.is_empty() {
            return;
        }
        for script in scripts {
            let id = inputs.get(script.position.0).map_or(0, |input| input.group);
            if let Some(Some((start, end))) = self.ends.get(&id) {
                script.scan_group = Some(*start..*end);
                if self.early_provides.contains(&id) {
                    script.group_end = Some(script.group_end.unwrap_or(0).max(*end));
                }
            }
        }
    }
}

/// A positional script changes the format of subsequent inputs until the
/// next command-line format option. A binary file cannot change the format.
#[derive(Clone, Copy)]
pub struct InputModes<'a> {
    resets: &'a [(usize, bool)],
    target: Option<bool>,
}

impl<'a> InputModes<'a> {
    pub fn new(resets: &'a [(usize, bool)]) -> Self {
        Self { resets, target: None }
    }

    pub fn binary(&mut self, index: usize, input: &Input<'_>) -> bool {
        while let Some((event, rest)) = self.resets.split_first()
            && event.0 <= index
        {
            self.resets = rest;
            self.target = None;
        }
        self.target.unwrap_or(input.binary)
    }

    pub fn observe(&mut self, group: &anyhow::Result<RawGroup<'_>>) {
        if let Ok(group) = group {
            self.target = group.input_target().or(self.target);
        }
    }

    /// The initial parallel opens can mistake an embedded file's ELF
    /// header for the link's architecture. Recompute target evidence only
    /// when a script actually changes a directly named file's format.
    pub fn target_inputs<'arg>(
        mut self,
        inputs: &[Input<'arg>],
        groups: &[anyhow::Result<RawGroup<'_>>],
    ) -> Option<Vec<Input<'arg>>> {
        use bald_args_common::InputKind;
        let mut changed = None;
        for (index, (input, group)) in inputs.iter().zip(groups).enumerate() {
            let binary = self.binary(index, input);
            if binary != input.binary && matches!(input.kind, InputKind::File(_) | InputKind::NativeFile(_)) {
                changed.get_or_insert_with(|| inputs.to_vec())[index].binary = binary;
            }
            if !binary || input.script_applied {
                self.observe(group);
            }
        }
        changed
    }
}
