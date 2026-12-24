//! Whether any library asks for a name without a version.
use bald_dynamic::{DsoRefKind, SharedObject};
use rustc_hash::FxHashSet;
use std::cell::OnceCell;

/// Comparing fewer names than this with every reference costs less than
/// hashing the references.
const MIN_NAMES: usize = 64;
const MIN_COMPARISONS: usize = 1 << 20;

pub struct Requests<'a, 'link> {
    dsos: Vec<&'a SharedObject<'link>>,
    /// Every requested name, gathered for the first question; `None` where
    /// few questions need it.
    names: Option<OnceCell<FxHashSet<&'link [u8]>>>,
}

impl<'a, 'link> Requests<'a, 'link> {
    /// For about `names` questions about `dsos`.
    pub fn new(dsos: impl Iterator<Item = &'a SharedObject<'link>>, names: usize) -> Self {
        let dsos: Vec<_> = dsos.collect();
        let references = || dsos.iter().map(|dso| dso.refs.len()).sum::<usize>();
        let indexed = names >= MIN_NAMES && names.saturating_mul(references()) >= MIN_COMPARISONS;
        Self { names: indexed.then(OnceCell::new), dsos }
    }

    /// Whether a library refers to `name`, which no DT_NEEDED entry or
    /// versioned reference does.
    pub fn contains(&self, name: &[u8]) -> bool {
        let mut requested = (self.dsos.iter().flat_map(|dso| &dso.refs))
            .filter(|reference| reference.kind != DsoRefKind::Needed && !reference.versioned)
            .map(|reference| reference.name);
        match &self.names {
            Some(names) => names.get_or_init(|| requested.collect()).contains(name),
            None => requested.any(|requested| requested == name),
        }
    }
}
