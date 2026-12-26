//! Output sections by name.
use bald_macho_core::OutSec;
use rustc_hash::FxHashMap;

/// Finds output sections by segment and section name, while some are added.
#[derive(Default)]
pub struct ByName {
    /// The first of each name among the first `indexed` sections.
    first: FxHashMap<String, FxHashMap<String, usize>>,
    indexed: usize,
}

impl ByName {
    /// Fewer sections than this are quicker to try in turn.
    pub const MIN: usize = 64;

    /// The first section that `names` gives these names.
    pub fn find<'o>(
        &mut self,
        out_secs: &'o [OutSec],
        names: impl Fn(&'o OutSec) -> (&'o str, &'o str),
        (segment, section): (&str, &str),
    ) -> Option<usize> {
        if out_secs.len() < Self::MIN {
            return out_secs.iter().position(|out| names(out) == (segment, section));
        }
        for (index, out) in out_secs.iter().enumerate().skip(self.indexed) {
            let (segment, section) = names(out);
            self.first.entry(segment.to_owned()).or_default().entry(section.to_owned()).or_insert(index);
        }
        self.indexed = out_secs.len();
        self.first.get(segment)?.get(section).copied()
    }
}

/// An output section's own names.
pub fn own_names(out: &OutSec) -> (&str, &str) {
    (&out.segname, &out.sectname)
}
