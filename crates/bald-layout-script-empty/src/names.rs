//! Output sections by name, for scripts that ask about many of them.
use bald_layout_merge_types::OutputSection;
use std::cell::OnceCell;

/// The indices of one pass's output sections, sorted by name. A pass changes
/// neither their number nor their names.
#[derive(Default)]
pub struct SectionNames(OnceCell<Vec<u32>>);

impl SectionNames {
    /// The first of `sections` with this name that `accept` takes.
    pub fn find(&self, sections: &[OutputSection], name: &[u8], accept: impl Fn(usize) -> bool) -> Option<usize> {
        if sections.len() < 128 {
            return (0..sections.len()).find(|&index| sections[index].name.as_ref() == name && accept(index));
        }
        let name_at = |&index: &u32| &*sections[index as usize].name;
        let sorted = self.0.get_or_init(|| {
            let mut sorted: Vec<u32> = (0..sections.len() as u32).collect();
            sorted.sort_by_key(name_at);
            sorted
        });
        let first = sorted.partition_point(|index| name_at(index) < name);
        let mut same = sorted[first..].iter().take_while(|&index| name_at(index) == name);
        same.find(|&&index| accept(index as usize)).map(|&index| index as usize)
    }
}
