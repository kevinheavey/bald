use std::ffi::{OsStr, OsString};

/// The names of the `-T` scripts, by their order, and those that they INCLUDE.
#[derive(Debug, Default)]
pub struct ScriptNames {
    given: rustc_hash::FxHashMap<OsString, usize>,
    included: rustc_hash::FxHashSet<OsString>,
}

impl ScriptNames {
    /// Note a script's name, unless it came before.
    pub fn give(&mut self, name: &str) -> bool {
        let order = self.given.len();
        let new = !self.included.contains(OsStr::new(name)) && !self.contains(name);
        if new {
            self.given.insert(name.into(), order);
        }
        new
    }

    /// Note the names that a script INCLUDEs, and find the first script that has one of them.
    pub fn include(&mut self, names: Vec<OsString>) -> Option<OsString> {
        let first = names.iter().filter(|name| self.given.contains_key(*name)).min_by_key(|name| self.given[*name]);
        let first = first.cloned();
        self.included.extend(names);
        first
    }

    pub fn contains(&self, name: &str) -> bool {
        self.given.contains_key(OsStr::new(name))
    }

    pub fn is_empty(&self) -> bool {
        self.given.is_empty()
    }
}

#[test]
fn a_name_that_was_given_or_included_may_not_be_given_again() {
    let mut names = ScriptNames::default();
    assert!(names.is_empty() && names.give("b") && names.give("a"));
    assert!(!names.give("b") && names.contains("a") && !names.contains("c"));
    assert_eq!(names.include(vec!["c".into(), "c".into()]), None);
    assert!(!names.give("c") && !names.contains("c"));
    // The first script by order, not the first name.
    assert_eq!(names.include(vec!["d".into(), "a".into(), "b".into()]), Some("b".into()));
}
