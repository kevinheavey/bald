//! Where each of an object's sections lands, and which the image keeps.

use bald_pe_write_plan::Placement;

/// One object's placements, by section, and which sections the image kept.
/// A C++ object's inline functions are mostly other objects' copies: 2.9 of
/// Debug Clang's 12.7 million sections are kept, so passes over the image's
/// contents walk [`Self::kept`].
#[derive(Clone, Default)]
pub struct Placements {
    all: Vec<Placement>,
    /// The sections retained at first, ascending; a script may drop more.
    kept: Box<[u32]>,
    any_collected: bool,
}

impl From<Vec<Placement>> for Placements {
    fn from(all: Vec<Placement>) -> Self {
        let kept = (0u32..).zip(&all).filter(|(_, placement)| !placement.dropped()).map(|(at, _)| at).collect();
        Self { kept, any_collected: all.iter().any(Placement::collected), all }
    }
}

impl Placements {
    /// The sections in the image, in order.
    pub fn kept(&self) -> impl Iterator<Item = (usize, &Placement)> + Clone {
        debug_assert!(
            self.all.iter().filter(|p| !p.dropped()).count() <= self.kept.len(),
            "a dropped section came back"
        );
        self.kept.iter().map(|&at| (at as usize, &self.all[at as usize])).filter(|(_, placement)| !placement.dropped())
    }
    pub fn for_each_kept(&mut self, mut change: impl FnMut(usize, &mut Placement)) {
        for &at in &self.kept {
            let placement = &mut self.all[at as usize];
            if !placement.dropped() {
                change(at as usize, placement);
            }
        }
    }
    /// Whether /OPT:REF collected any of the object's sections.
    pub fn any_collected(&self) -> bool {
        self.any_collected
    }
}

impl std::ops::Deref for Placements {
    type Target = [Placement];
    fn deref(&self) -> &[Placement] {
        &self.all
    }
}

impl std::ops::DerefMut for Placements {
    fn deref_mut(&mut self) -> &mut [Placement] {
        &mut self.all
    }
}

impl FromIterator<Placement> for Placements {
    fn from_iter<I: IntoIterator<Item = Placement>>(placements: I) -> Self {
        placements.into_iter().collect::<Vec<_>>().into()
    }
}

impl<'a> IntoIterator for &'a Placements {
    type Item = &'a Placement;
    type IntoIter = std::slice::Iter<'a, Placement>;
    fn into_iter(self) -> Self::IntoIter {
        self.all.iter()
    }
}

impl<'a> IntoIterator for &'a mut Placements {
    type Item = &'a mut Placement;
    type IntoIter = std::slice::IterMut<'a, Placement>;
    fn into_iter(self) -> Self::IntoIter {
        self.all.iter_mut()
    }
}

#[cfg(test)]
mod tests {
    use super::Placements;
    use bald_pe_write_plan::{Disposition, Placement};

    #[test]
    fn kept_sections_leave_out_what_was_or_is_dropped() {
        let with = |disposition| Placement { disposition, ..Placement::default() };
        let mut placements = Placements::from(vec![
            with(Disposition::Discarded),
            with(Disposition::Retained),
            with(Disposition::Collected),
            with(Disposition::Retained),
        ]);
        assert!(placements.any_collected());
        assert_eq!(placements.kept().map(|(at, _)| at).collect::<Vec<_>>(), [1, 3]);
        placements.for_each_kept(|at, placement| placement.off = at as u64);
        assert_eq!(placements.iter().map(|placement| placement.off).collect::<Vec<_>>(), [0, 1, 0, 3]);
        placements[1].discard_by_script();
        assert_eq!(placements.kept().map(|(at, _)| at).collect::<Vec<_>>(), [3]);
    }
}
