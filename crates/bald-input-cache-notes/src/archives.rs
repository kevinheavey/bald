//! Opt-in archive occurrence identity for linker reports, independent of paths.
use bald_par::Mutex;
use rustc_hash::FxHashSet;

type SourceKey = (usize, usize);

struct Occurrence {
    name: String,
    position: usize,
    members: Vec<SourceKey>,
}

#[derive(Default)]
pub struct Archives(Mutex<Vec<Occurrence>>);

impl Archives {
    /// Called once per actual archive opening. Members' retained name buffers
    /// identify that opening even when a path or member basename is repeated.
    pub fn record<'a>(&self, name: &str, position: usize, names: impl Iterator<Item = &'a str>) {
        let members = names.map(|name| (name.as_ptr() as usize, name.len())).collect();
        let occurrence = Occurrence { name: name.to_owned(), position, members };
        self.0.with(|archives| archives.push(occurrence));
    }

    pub fn counts(&self, selected: impl Iterator<Item = SourceKey>) -> Vec<(String, usize, usize)> {
        let selected: FxHashSet<_> = selected.collect();
        self.0.with(|archives| Self::counts_of(archives, &selected))
    }

    fn counts_of(archives: &[Occurrence], selected: &FxHashSet<SourceKey>) -> Vec<(String, usize, usize)> {
        let mut order: Vec<_> = (0..archives.len()).collect();
        // Top-level expansion is parallel; expansion within an input script is
        // sequential, so insertion order breaks ties within a command position.
        order.sort_by_key(|&index| (archives[index].position, index));
        order
            .into_iter()
            .map(|index| {
                let archive = &archives[index];
                let extracted = archive.members.iter().filter(|member| selected.contains(member)).count();
                (archive.name.clone(), archive.members.len(), extracted)
            })
            .collect()
    }
}
