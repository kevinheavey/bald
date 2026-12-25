//! Where each of an object's sections lands, and which the image keeps.

use bald_pe_write_plan::{Disposition, Placement};
use bald_pe_write_types::OutputSectionId;

/// Where a section lands that the image leaves out.
const fn left_out(disposition: Disposition) -> Placement {
    Placement {
        script_sequence: 0,
        out: OutputSectionId::from_usize_unchecked(0),
        off: 0,
        disposition,
        folded: false,
        local_only: false,
    }
}

/// That of one that lost to another object's copy of it.
static LOST: Placement = left_out(Disposition::Discarded);
/// That of one that nothing reached.
static COLLECTED: Placement = left_out(Disposition::Collected);

/// One object's placements, by section, and which sections the image kept.
/// A C++ object's inline functions are mostly other objects' copies: 2.9 of
/// Debug Clang's 12.7 million sections are kept, so passes over the image's
/// contents walk [`Self::kept`], and the others take a bit each here.
#[derive(Clone, Default)]
pub struct Placements {
    slots: Slots,
    /// Those of the sections with one of their own, in order.
    stored: Vec<Placement>,
    /// A bit for each section that nothing reached, if there are any.
    collected: Vec<u64>,
}

/// Which of an object's sections have a placement of their own.
#[derive(Clone, Default)]
pub struct Slots {
    /// For each 64 sections, which do, and how many before them do.
    blocks: Vec<(u64, u32)>,
    sections: usize,
}

impl Slots {
    /// The position of a section's placement among those stored.
    #[inline]
    pub fn get(&self, section: usize) -> Option<usize> {
        let &(own, before) = self.blocks.get(section / 64)?;
        let bit = 1u64 << (section % 64);
        (own & bit != 0).then(|| before as usize + (own & (bit - 1)).count_ones() as usize)
    }

    /// Give a section a placement: its position among those stored.
    fn insert(&mut self, section: usize) -> usize {
        assert!(section < self.sections, "the object has no section {section}");
        self.blocks[section / 64].0 |= 1 << (section % 64);
        for (_, before) in &mut self.blocks[section / 64 + 1..] {
            *before += 1;
        }
        self.get(section).expect("the section was just given one")
    }

    /// The sections with a placement of their own, ascending.
    fn sections(&self) -> impl Iterator<Item = usize> + Clone + '_ {
        self.blocks.iter().enumerate().flat_map(|(at, &(own, _))| {
            let after = |&own: &u64| Some(own & own.wrapping_sub(1)).filter(|&own| own != 0);
            let first = Some(own).filter(|&own| own != 0);
            std::iter::successors(first, after).map(move |own| at * 64 + own.trailing_zeros() as usize)
        })
    }
}

/// Makes a [`Placements`] of an object's sections in order.
pub struct Builder(Placements);

impl Builder {
    /// One of `sections` sections, which all lost unless told otherwise.
    pub fn new(sections: usize) -> Self {
        let slots = Slots { blocks: vec![(0, 0); sections.div_ceil(64)], sections };
        Self(Placements { slots, ..Placements::default() })
    }

    /// Where `section` lands, after those told before.
    #[inline]
    pub fn place(&mut self, section: usize, placement: Placement) {
        let Placements { slots, stored, .. } = &mut self.0;
        let (own, _) = &mut slots.blocks[section / 64];
        assert!(*own >> (section % 64) == 0, "sections come in order");
        *own |= 1 << (section % 64);
        stored.push(placement);
    }

    /// Nothing reached `section`.
    #[inline]
    pub fn collect(&mut self, section: usize) {
        let Placements { slots, collected, .. } = &mut self.0;
        if collected.is_empty() {
            collected.resize(slots.blocks.len(), 0);
        }
        collected[section / 64] |= 1 << (section % 64);
    }

    pub fn finish(self) -> Placements {
        let mut placements = self.0;
        let mut count = 0;
        for (own, before) in &mut placements.slots.blocks {
            *before = count;
            count += own.count_ones();
        }
        placements
    }
}

impl From<Vec<Placement>> for Placements {
    fn from(all: Vec<Placement>) -> Self {
        Self::from(&all[..])
    }
}

impl From<&[Placement]> for Placements {
    fn from(all: &[Placement]) -> Self {
        let mut builder = Builder::new(all.len());
        for (section, &placement) in all.iter().enumerate() {
            if placement == COLLECTED {
                builder.collect(section);
            } else if placement != LOST {
                builder.place(section, placement);
            }
        }
        builder.finish()
    }
}

impl Placements {
    /// Those of an object without sections.
    pub const NONE: &'static Self =
        &Self { slots: Slots { blocks: Vec::new(), sections: 0 }, stored: Vec::new(), collected: Vec::new() };

    /// How many sections the object has.
    pub fn len(&self) -> usize {
        self.slots.sections
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn is_collected(&self, section: usize) -> bool {
        self.collected.get(section / 64).is_some_and(|bits| bits >> (section % 64) & 1 != 0)
    }
    #[inline]
    pub fn get(&self, section: usize) -> Option<&Placement> {
        match self.slots.get(section) {
            Some(slot) => Some(&self.stored[slot]),
            None if section >= self.len() => None,
            None => Some(if self.is_collected(section) { &COLLECTED } else { &LOST }),
        }
    }
    /// Every section's, in order.
    pub fn iter(&self) -> Iter<'_> {
        Iter { placements: self, sections: 0..self.len() }
    }
    /// The sections in the image, in order.
    pub fn kept(&self) -> impl Iterator<Item = (usize, &Placement)> + Clone {
        self.slots.sections().zip(&self.stored).filter(|(_, placement)| !placement.dropped())
    }
    pub fn for_each_kept(&mut self, mut change: impl FnMut(usize, &mut Placement)) {
        for (section, placement) in self.slots.sections().zip(&mut self.stored) {
            if !placement.dropped() {
                change(section, placement);
            }
        }
    }
    /// The placements stored, in order, all of those that can change, and
    /// where a section's is among them.
    pub fn stored_mut(&mut self) -> (&Slots, &mut [Placement]) {
        (&self.slots, &mut self.stored)
    }
    /// Every placement stored, in order, to change: all but those of
    /// sections that the image leaves out.
    pub fn each_mut(&mut self) -> std::slice::IterMut<'_, Placement> {
        self.stored.iter_mut()
    }
    /// Whether /OPT:REF collected any of the object's sections.
    pub fn any_collected(&self) -> bool {
        !self.collected.is_empty() || self.stored.iter().any(Placement::collected)
    }
}

impl std::ops::Index<usize> for Placements {
    type Output = Placement;
    #[inline]
    fn index(&self, section: usize) -> &Placement {
        self.get(section).expect("the object has the section")
    }
}

impl std::ops::IndexMut<usize> for Placements {
    fn index_mut(&mut self, section: usize) -> &mut Placement {
        let slot = self.slots.get(section).unwrap_or_else(|| {
            let before = if self.is_collected(section) { COLLECTED } else { LOST };
            let slot = self.slots.insert(section);
            self.stored.insert(slot, before);
            slot
        });
        &mut self.stored[slot]
    }
}

/// Every section's placement, in order.
#[derive(Clone)]
pub struct Iter<'a> {
    placements: &'a Placements,
    sections: std::ops::Range<usize>,
}

impl<'a> Iterator for Iter<'a> {
    type Item = &'a Placement;
    #[inline]
    fn next(&mut self) -> Option<&'a Placement> {
        self.sections.next().map(|section| &self.placements[section])
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.sections.size_hint()
    }
}
impl ExactSizeIterator for Iter<'_> {}

impl<'a> IntoIterator for &'a Placements {
    type Item = &'a Placement;
    type IntoIter = Iter<'a>;
    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}

impl FromIterator<Placement> for Placements {
    fn from_iter<I: IntoIterator<Item = Placement>>(placements: I) -> Self {
        placements.into_iter().collect::<Vec<_>>().into()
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

    #[test]
    fn sections_are_found_past_those_that_lost() {
        let own = |at: usize| at % 3 == 1 || at % 64 > 60;
        let placement = |at: usize| match own(at) {
            true => Placement { disposition: Disposition::Retained, off: at as u64, ..Placement::default() },
            false => Placement { disposition: Disposition::Discarded, ..Placement::default() },
        };
        let mut placements: Placements = (0..200).map(placement).collect();
        assert_eq!(placements.len(), 200);
        assert!((0..200).all(|at| placements[at] == placement(at)) && placements.get(200).is_none());
        assert!(placements.iter().copied().eq((0..200).map(placement)));
        let (slots, stored) = placements.stored_mut();
        assert_eq!(stored.len(), (0..200).filter(|&at| own(at)).count());
        assert_eq!(slots.get(4).map(|slot| stored[slot].off), Some(4));
        // One that lost gets a place of its own when it is changed.
        placements[63].off = 7;
        placements[66].off = 9;
        assert!((0..200).filter(|&at| at != 63 && at != 66).all(|at| placements[at] == placement(at)));
        assert_eq!((placements[63].off, placements[66].off), (7, 9));
    }

    #[test]
    fn collected_sections_are_told_from_lost_ones_and_can_be_changed() {
        use super::Builder;
        let disposition = |at: usize| [Disposition::Retained, Disposition::Discarded, Disposition::Collected][at % 3];
        let placement = |at: usize| Placement {
            off: if at.is_multiple_of(3) { at as u64 } else { 0 },
            disposition: disposition(at),
            ..Placement::default()
        };
        let mut builder = Builder::new(150);
        for at in 0..150 {
            match disposition(at) {
                Disposition::Retained => builder.place(at, placement(at)),
                Disposition::Collected => builder.collect(at),
                Disposition::Discarded => {}
            }
        }
        let mut placements = builder.finish();
        let all: Vec<Placement> = (0..150).map(placement).collect();
        assert!(placements.iter().eq(&all) && Placements::from(all).iter().eq(placements.iter()));
        assert!(placements.any_collected() && !Builder::new(3).finish().any_collected());
        assert_eq!(placements.kept().map(|(at, _)| at).collect::<Vec<_>>(), (0..150).step_by(3).collect::<Vec<_>>());
        // Neither a lost nor a collected section forgets what it was.
        placements[70].off = 1;
        placements[71].off = 2;
        assert_eq!((placements[70].off, placements[70].disposition), (1, disposition(70)));
        assert_eq!((placements[71].off, placements[71].disposition), (2, disposition(71)));
        assert_eq!(placements[72], placement(72));
    }
}
