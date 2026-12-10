use std::collections::BTreeSet;

/// Unique --wrap names in first-occurrence order, with indexed lookup for symbol resolution.
#[derive(Clone, Debug, Default)]
pub struct WrapNames {
    order: Vec<String>,
    members: BTreeSet<String>,
}

impl WrapNames {
    pub fn insert(&mut self, name: &str) {
        if self.members.insert(name.to_owned()) {
            self.order.push(name.to_owned());
        }
    }

    pub fn contains(&self, name: &str) -> bool {
        self.members.contains(name)
    }

    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    pub fn names(&self) -> &[String] {
        &self.order
    }

    /// LTO must preserve a requested symbol and each of its two linker aliases.
    pub fn visible_to_lto(&self, name: &str) -> bool {
        !self.is_empty() && (self.contains(name) || alias_target(name).is_some_and(|target| self.contains(target)))
    }

    pub fn replace_with_resolved(&mut self, wraps: &ResolvedWraps) {
        self.order.clone_from(&wraps.0);
        self.members = wraps.0.iter().cloned().collect();
    }

    pub fn resolve(&self) -> WrapResolution<'_> {
        WrapResolution { pending: self.order.iter(), selected: ResolvedWraps(Vec::new()) }
    }
}

fn alias_target(name: &str) -> Option<&str> {
    name.strip_prefix("__real_").or_else(|| name.strip_prefix("__wrap_"))
}

/// Archive extraction can introduce names between successive --wrap decisions.
pub struct WrapResolution<'a> {
    pending: std::slice::Iter<'a, String>,
    selected: ResolvedWraps,
}

impl WrapResolution<'_> {
    pub fn next(&mut self, present: impl FnOnce(&str) -> bool) -> bool {
        let Some(name) = self.pending.next() else { return false };
        let original = alias_target(name);
        if present(name) || original.is_some_and(|n| self.names().iter().any(|earlier| earlier == n)) {
            self.selected.0.push(name.clone());
        }
        true
    }

    pub fn names(&self) -> &[String] {
        self.selected.names()
    }

    pub fn finish(self) -> ResolvedWraps {
        self.selected
    }
}

/// Only names present when their request was considered may redirect a reference.
pub struct ResolvedWraps(Vec<String>);

impl ResolvedWraps {
    pub fn names(&self) -> &[String] {
        &self.0
    }
}

#[cfg(kani)]
mod proofs;
