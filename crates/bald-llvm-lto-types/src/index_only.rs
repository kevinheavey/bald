//! Whether ThinLTO stops after indexing, and which file receives its module list.
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct IndexOnly(State);

#[derive(Clone, Debug, Default, Eq, PartialEq)]
enum State {
    #[default]
    Link,
    Index,
    List(PathBuf),
}

impl IndexOnly {
    /// A bare enable leaves a prior list alone. A joined empty operand clears it.
    pub fn request(&mut self, operand: Option<&Path>) {
        match operand {
            Some(path) if !path.as_os_str().is_empty() => self.0 = State::List(path.to_owned()),
            Some(_) => self.0 = State::Index,
            None if !self.enabled() => self.0 = State::Index,
            None => {}
        }
    }

    pub fn enabled(&self) -> bool {
        !matches!(self.0, State::Link)
    }

    pub fn list(&self) -> Option<&Path> {
        match &self.0 {
            State::List(path) => Some(path),
            State::Index | State::Link => None,
        }
    }
}
