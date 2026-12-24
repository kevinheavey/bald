//! What a link that names its inputs anew does to the names a re-placing
//! state keeps. A state finds its objects by name, so every object takes its
//! new one, whether the link changed the object or only its path. One left
//! under its old name would be patched where the full link put it, not where
//! it is.
use bald_elf_replace_old::stable;
use bald_elf_replace_state::State;
use bald_fast_relink_plan::CacheRenamePlan;
use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroU128;
use std::path::Path;
use std::sync::Arc;

type Verified = Vec<(String, u64)>;

/// The inputs of a link that have another stable name than the last link
/// gave them, by that name.
pub struct Renames(BTreeMap<String, String>);

impl Renames {
    pub fn of(plan: Option<&CacheRenamePlan>) -> Self {
        let pairs = plan.into_iter().flat_map(|plan| &plan.renamed);
        Self(pairs.map(|(was, is)| (stable(was), stable(is))).filter(|(was, is)| was != is).collect())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The name of `key`, an object or an `archive(member)`, from now on.
    fn now(&self, key: &str) -> Option<String> {
        if let Some(now) = self.0.get(key) {
            return Some(now.clone());
        }
        let (archive, member) = key.strip_suffix(')')?.split_once('(')?;
        Some(format!("{}({member})", self.0.get(archive)?))
    }

    fn apply(&self, key: &mut String) {
        if let Some(now) = self.now(key) {
            *key = now;
        }
    }

    /// `state` as the next link looks its objects up. Refused if two of them
    /// would then have one name.
    pub fn follow(&self, mut state: State) -> Result<State, String> {
        if self.is_empty() {
            return Ok(state);
        }
        for object in &mut state.objects {
            self.apply(&mut object.key);
        }
        let mut known = BTreeSet::new();
        if !state.objects.iter().all(|object| known.insert(object.key.as_str())) {
            return Err("two objects laid out again would have one name".into());
        }
        if state.unchanged.iter().any(|(key, _)| self.now(key).is_some()) {
            let mut unchanged = Arc::unwrap_or_clone(std::mem::take(&mut state.unchanged));
            unchanged.iter_mut().for_each(|(key, _)| self.apply(key));
            unchanged.sort();
            unchanged.dedup();
            // Two contents under one name tell nothing of either.
            let double: BTreeSet<String> =
                unchanged.windows(2).filter(|pair| pair[0].0 == pair[1].0).map(|pair| pair[0].0.clone()).collect();
            unchanged.retain(|(key, _)| !double.contains(key));
            state.unchanged = Arc::new(unchanged);
        }
        if let Some(members) = &mut state.selected_members {
            let sorted = members.is_sorted();
            members.iter_mut().for_each(|key| self.apply(key));
            if sorted {
                members.sort_unstable();
            }
        }
        Ok(state)
    }

    /// [`State::remember`] what this link verified, by the names it had.
    pub fn remember(&self, mut state: State, verified: Verified) -> Result<State, String> {
        state.remember(verified);
        self.follow(state)
    }

    /// [`State::remember_for_image`] for a link that changed no object.
    pub fn save(&self, state: State, cache: &Path, verified: Verified) -> Result<Option<NonZeroU128>, String> {
        self.remember(state, verified)?.remember_for_image(cache, Vec::new())
    }
}
