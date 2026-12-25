//! Where each of an object's sections lands, and which the image keeps.

use bald_pe_write_plan::{Disposition, Placement};
use bald_pe_write_types::OutputSectionId;

/// Where a section lands that lost to another object's copy of it.
static LOST: Placement = Placement {
    script_sequence: 0,
    out: OutputSectionId::from_usize_unchecked(0),
    off: 0,
    disposition: Disposition::Discarded,
    folded: false,
    local_only: false,
};

fn lost(placement: &Placement) -> bool {
    placement.discarded() && *placement == LOST
}

/// One object's placements, by section, and which sections the image kept.
/// A C++ object's inline functions are mostly other objects' copies: 2.9 of
/// Debug Clang's 12.7 million sections are kept, so passes over the image's
/// contents walk [`Self::kept`], and the copies take no memory here.
#[derive(Clone, Default)]
pub struct Placements {
    slots: Slots,
    /// Those of the sections that did not lose, in order.
    stored: Vec<Placement>,
    /// The sections retained at first, ascending; a script may drop more.
    kept: Vec<u32>,
    any_collected: bool,
}

/// Which of an object's sections have a placement of their own.
#[derive(Clone, Default)]
pub struct Slots {
    /// For each 64 sections, which do, and how many before them do.
    blocks: Vec<(u64, u32)>,
    sections: usize,
}

impl Slots {
    fn of(placements: &[Placement]) -> Self {
        let mut before = 0;
        let blocks = (placements.chunks(64))
            .map(|placements| {
                let own = |(at, placement): (usize, &Placement)| u64::from(!lost(placement)) << at;
                let bits = placements.iter().enumerate().map(own).fold(0, |bits, bit| bits | bit);
                let block = (bits, before);
                before += bits.count_ones();
                block
            })
            .collect();
        Self { blocks, sections: placements.len() }
    }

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
}

impl From<Vec<Placement>> for Placements {
    fn from(all: Vec<Placement>) -> Self {
        Self::from(&all[..])
    }
}

impl From<&[Placement]> for Placements {
    fn from(all: &[Placement]) -> Self {
        let slots = Slots::of(all);
        let count = slots.blocks.last().map_or(0, |(own, before)| before + own.count_ones());
        let mut stored = Vec::with_capacity(count as usize);
        stored.extend(all.iter().filter(|placement| !lost(placement)));
        let kept = (0u32..).zip(all).filter(|(_, placement)| !placement.dropped()).map(|(at, _)| at).collect();
        Self { slots, stored, kept, any_collected: all.iter().any(Placement::collected) }
    }
}

impl Placements {
    /// Those of an object without sections.
    pub const NONE: &'static Self = &Self {
        slots: Slots { blocks: Vec::new(), sections: 0 },
        stored: Vec::new(),
        kept: Vec::new(),
        any_collected: false,
    };

    /// How many sections the object has.
    pub fn len(&self) -> usize {
        self.slots.sections
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    #[inline]
    pub fn get(&self, section: usize) -> Option<&Placement> {
        match self.slots.get(section) {
            Some(slot) => Some(&self.stored[slot]),
            None => (section < self.len()).then_some(&LOST),
        }
    }
    /// Every section's, in order.
    pub fn iter(&self) -> Iter<'_> {
        Iter { placements: self, sections: 0..self.len() }
    }
    /// The sections in the image, in order.
    pub fn kept(&self) -> impl Iterator<Item = (usize, &Placement)> + Clone {
        debug_assert!(
            self.stored.iter().filter(|p| !p.dropped()).count() <= self.kept.len(),
            "a dropped section came back"
        );
        self.kept.iter().map(|&at| (at as usize, &self[at as usize])).filter(|(_, placement)| !placement.dropped())
    }
    pub fn for_each_kept(&mut self, mut change: impl FnMut(usize, &mut Placement)) {
        for &at in &self.kept {
            let slot = self.slots.get(at as usize).expect("a kept section has a placement");
            let placement = &mut self.stored[slot];
            if !placement.dropped() {
                change(at as usize, placement);
            }
        }
    }
    /// The placements stored, in order, all of those that can change, and
    /// where a section's is among them.
    pub fn stored_mut(&mut self) -> (&Slots, &mut [Placement]) {
        (&self.slots, &mut self.stored)
    }
    /// Every placement stored, in order, to change: all but those of the
    /// sections that lost.
    pub fn each_mut(&mut self) -> std::slice::IterMut<'_, Placement> {
        self.stored.iter_mut()
    }
    /// Whether /OPT:REF collected any of the object's sections.
    pub fn any_collected(&self) -> bool {
        self.any_collected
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
            let slot = self.slots.insert(section);
            self.stored.insert(slot, LOST);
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
}
