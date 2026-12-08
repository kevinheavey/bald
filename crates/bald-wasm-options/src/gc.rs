//! Effective section collection and reporting after output-mode validation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GarbageCollection {
    Disabled,
    Collect { report: bool },
}

impl GarbageCollection {
    pub fn new(collect: bool, print: bool) -> Self {
        if collect { Self::Collect { report: print } } else { Self::Disabled }
    }

    pub fn enabled(self) -> bool {
        matches!(self, Self::Collect { .. })
    }

    pub fn reports(self) -> bool {
        matches!(self, Self::Collect { report: true })
    }
}
