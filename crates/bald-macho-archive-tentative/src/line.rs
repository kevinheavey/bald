//! The places of loaded members on the command line.
use anyhow::Result;
use bald_macho_input::MachoObject;

/// Which archive members became objects, to find their places on the command
/// line again. Members are given to each extraction in that order.
#[derive(Default)]
pub struct Line {
    /// For each time that members were loaded, the place of the first in the
    /// objects, and the place of each among the members left at the time.
    loaded: Vec<(usize, Vec<usize>)>,
    /// Whether a member was loaded for its data under a tentative name.
    pub(crate) overridden: bool,
}

impl Line {
    /// Members that were at these places are the objects from `first` on.
    pub fn note(&mut self, first: usize, places: Vec<usize>) {
        if !places.is_empty() {
            self.loaded.push((first, places));
        }
    }

    /// Place the objects as on the command line if a member was loaded for a
    /// tentative name. `left` is how many members are not loaded.
    pub(crate) fn place(&self, objects: &mut [MachoObject<'_>], left: usize) -> Result<()> {
        if !self.overridden {
            return Ok(());
        }
        // Put the loaded members back where they were, the last ones first.
        // Archives that objects asked for since then only follow.
        let mut line: Vec<Option<usize>> = vec![None; left];
        for (first, places) in self.loaded.iter().rev() {
            let mut back: Vec<_> = places.iter().copied().zip(*first..).collect();
            back.sort_unstable();
            let mut full = Vec::with_capacity(line.len() + back.len());
            let mut rest = line.into_iter();
            for (place, object) in back {
                full.extend(rest.by_ref().take(place - full.len()));
                full.push(Some(object));
            }
            full.extend(rest);
            line = full;
        }
        // Files that aren't from these archives stay before or after them.
        let start = self.loaded.first().map_or(objects.len(), |(first, _)| *first);
        let mut places = vec![usize::MAX; objects.len()];
        places[..start].fill(0);
        for (place, object) in line.into_iter().flatten().enumerate() {
            places[object] = place + 1;
        }
        let mut order: Vec<_> = (0..objects.len()).collect();
        order.sort_by_key(|&object| places[object]);
        for (rank, object) in order.into_iter().enumerate() {
            objects[object].layout_order = u32::try_from(rank + 1)?;
        }
        Ok(())
    }
}
