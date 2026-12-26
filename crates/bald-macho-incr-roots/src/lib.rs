//! Command-line roots refer through linker-created alias chains.
use rustc_hash::{FxHashMap, FxHashSet};

pub struct Roots<'a> {
    /// Each alias's final target.
    targets: FxHashMap<&'a str, &'a str>,
    required: FxHashSet<&'a str>,
}
impl<'a> Roots<'a> {
    pub fn new(aliases: &'a [(String, String)], names: &[&'a str]) -> Self {
        let targets = bald_macho_aliases::targets(aliases);
        let required = names.iter().map(|&name| targets.get(name).copied().unwrap_or(name)).collect();
        Self { targets, required }
    }
    pub fn target<'b>(&'b self, name: &'b str) -> &'b str {
        self.targets.get(name).copied().unwrap_or(name)
    }
    pub fn requires(&self, name: &str) -> bool {
        self.required.contains(name)
    }
    pub fn required(&self) -> impl Iterator<Item = &'a str> + '_ {
        self.required.iter().copied()
    }
}
