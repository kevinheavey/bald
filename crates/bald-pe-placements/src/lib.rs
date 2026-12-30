//! Where each of an object's sections lands, and which the image keeps.

pub mod spans;

use bald_parallel_write::SharedMut;
use bald_pe_write_plan::{Disposition, Placement};
use bald_pe_write_types::{InputSectionRef, OutputSectionId};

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

    /// How many sections before `section` have one.
    fn before(&self, section: usize) -> usize {
        let (own, before) = self.blocks[section / 64];
        before as usize + (own & ((1 << (section % 64)) - 1)).count_ones() as usize
    }

    /// Count those before each block again.
    fn count(&mut self) {
        let mut count = 0;
        for (own, before) in &mut self.blocks {
            *before = count;
            count += own.count_ones();
        }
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
        placements.slots.count();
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

/// The output section that now holds what was in `id`, and how much further on
/// it begins there. `moves` has the one that each went into, if any.
pub fn destination(moves: &[Option<(OutputSectionId, u64)>], mut id: OutputSectionId) -> (OutputSectionId, u64) {
    let mut offset = 0u64;
    while let Some(&(next, by)) = moves[id.index()].as_ref() {
        (id, offset) = (next, offset.saturating_add(by));
    }
    (id, offset)
}

/// How far what is at `offset` goes up. `breaks` ascend by the offset where
/// each begins, and have how far all goes up from there to the next.
pub fn distance(breaks: &[(u64, u64)], offset: u64) -> u64 {
    match breaks.partition_point(|&(from, _)| from <= offset).checked_sub(1) {
        None => 0,
        Some(last) => breaks[last].1,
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
    /// Every placement stored, in order, to change: all but those of
    /// sections that the image leaves out.
    pub fn each_mut(&mut self) -> std::slice::IterMut<'_, Placement> {
        self.stored.iter_mut()
    }
    /// Moves up by `by` all that is in the output section `out` at `from` or
    /// behind it. None if an offset gets too large.
    pub fn shift(&mut self, out: OutputSectionId, from: u64, by: u64) -> Option<()> {
        for placement in &mut self.stored {
            if !placement.dropped() && placement.out == out && placement.off >= from {
                placement.off = placement.off.checked_add(by)?;
            }
        }
        Some(())
    }
    /// Sends what is in `from` to `to`, where `place` has an offset for its own.
    pub fn relocate(&mut self, from: OutputSectionId, to: OutputSectionId, place: impl Fn(u64) -> Option<u64>) {
        for placement in &mut self.stored {
            if !placement.dropped()
                && placement.out == from
                && let Some(off) = place(placement.off)
            {
                placement.out = to;
                placement.off = off;
            }
        }
    }
    /// Moves up what is in `out` at `from` or behind, but for the sections
    /// that stay.
    pub fn shift_but(&mut self, out: OutputSectionId, from: u64, by: u64, stays: impl Fn(usize) -> bool) -> Option<()> {
        let mut slot = 0;
        for (block, &(own, _)) in self.slots.blocks.iter().enumerate() {
            let mut own = own;
            while own != 0 {
                let section = block * 64 + own.trailing_zeros() as usize;
                own &= own - 1;
                let placement = &mut self.stored[slot];
                slot += 1;
                if !placement.dropped() && placement.out == out && placement.off >= from && !stays(section) {
                    placement.off = placement.off.checked_add(by)?;
                }
            }
        }
        Some(())
    }
    /// Moves up what is in `out`, by the `distance` that `breaks` have for it.
    pub fn spread(&mut self, out: OutputSectionId, breaks: &[(u64, u64)]) -> Option<()> {
        for placement in &mut self.stored {
            if !placement.dropped() && placement.out == out {
                placement.off = placement.off.checked_add(distance(breaks, placement.off))?;
            }
        }
        Some(())
    }
    /// Moves all of the output section `from` to the offset `by` in `to`.
    pub fn join(&mut self, from: OutputSectionId, to: OutputSectionId, by: u64) -> Option<()> {
        for placement in &mut self.stored {
            if !placement.dropped() && placement.out == from {
                placement.out = to;
                placement.off = placement.off.checked_add(by)?;
            }
        }
        Some(())
    }
    /// Sends all that is in each output section to another: `moved` has the
    /// section and how much further on. None if an offset overflows.
    pub fn send(&mut self, moved: &[(OutputSectionId, u64)]) -> Option<()> {
        for placement in &mut self.stored {
            if !placement.dropped() {
                let (out, by) = moved[placement.out.index()];
                placement.out = out;
                placement.off = placement.off.checked_add(by)?;
            }
        }
        Some(())
    }
    /// Change the placements of `sections`, which ascend. This makes room for
    /// all of them at once, where indexing would for each.
    pub fn change(&mut self, sections: impl Iterator<Item = usize> + Clone, mut change: impl FnMut(&mut Placement)) {
        let missing: Vec<usize> = sections.clone().filter(|&section| self.slots.get(section).is_none()).collect();
        if !missing.is_empty() {
            let mut stored = Vec::with_capacity(self.stored.len() + missing.len());
            let mut from = 0;
            for &section in &missing {
                let to = self.slots.before(section);
                stored.extend_from_slice(&self.stored[from..to]);
                stored.push(self[section]);
                from = to;
            }
            stored.extend_from_slice(&self.stored[from..]);
            self.stored = stored;
            for section in missing {
                self.slots.blocks[section / 64].0 |= 1 << (section % 64);
            }
            self.slots.count();
        }
        sections.for_each(|section| change(&mut self[section]));
    }
    /// Whether /OPT:REF collected any of the object's sections.
    pub fn any_collected(&self) -> bool {
        !self.collected.is_empty() || self.stored.iter().any(Placement::collected)
    }
}

/// The placements of all objects, for several threads to write different ones.
pub struct Writers<'p>(Vec<Writer<'p>>);

struct Writer<'p> {
    slots: &'p Slots,
    stored: SharedMut<'p, Placement>,
}

impl<'p> Writers<'p> {
    pub fn of(placements: &'p mut [Placements]) -> Self {
        let of = |placements: &'p mut Placements| Writer {
            slots: &placements.slots,
            stored: SharedMut::new(&mut placements.stored),
        };
        Self(placements.iter_mut().map(of).collect())
    }

    /// Whose placement `input` has, and which of those.
    fn find(&self, input: InputSectionRef) -> (SharedMut<'p, Placement>, usize) {
        let Writer { slots, stored } = &self.0[input.object().index()];
        let slot = slots.get(input.section().index()).expect("the section has a placement");
        assert!(slot < stored.len());
        (*stored, slot)
    }

    /// Give `input` a place, and leave the rest of its placement.
    ///
    /// # Safety
    ///
    /// No other thread may write the placement of `input`.
    pub unsafe fn place(&self, input: InputSectionRef, out: OutputSectionId, off: u64) {
        let (stored, slot) = self.find(input);
        // SAFETY: the index is in bounds, and the caller has only one writer.
        let old = unsafe { stored.read(slot) };
        // SAFETY: the same.
        unsafe { stored.write(slot, Placement { out, off, ..old }) };
    }

    /// Give `input` a placement.
    ///
    /// # Safety
    ///
    /// No other thread may write the placement of `input`.
    pub unsafe fn write(&self, input: InputSectionRef, placement: Placement) {
        let (stored, slot) = self.find(input);
        // SAFETY: the index is in bounds, and the caller has only one writer.
        unsafe { stored.write(slot, placement) };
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
        assert_eq!(placements.stored.len(), (0..200).filter(|&at| own(at)).count());
        assert_eq!(placements.slots.get(4).map(|slot| placements.stored[slot].off), Some(4));
        // One that lost gets a place of its own when it is changed.
        placements[63].off = 7;
        placements[66].off = 9;
        assert!((0..200).filter(|&at| at != 63 && at != 66).all(|at| placements[at] == placement(at)));
        assert_eq!((placements[63].off, placements[66].off), (7, 9));
    }

    #[test]
    fn sections_changed_together_are_as_if_changed_one_by_one() {
        let mut state = 1u32;
        let mut random = |below: usize| {
            state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
            (state >> 16) as usize % below
        };
        for case in 0..200 {
            let sections = 1 + random(300);
            let place = |at: usize| match random(3) {
                0 => super::LOST,
                1 => super::COLLECTED,
                _ => Placement { disposition: Disposition::Retained, off: at as u64, ..Placement::default() },
            };
            let mut together: Placements = (0..sections).map(place).collect();
            let mut single = together.clone();
            let changed: Vec<usize> = (0..sections).filter(|_| random(1 + case % 9) == 0).collect();
            together.change(changed.iter().copied(), |placement| placement.local_only = true);
            for section in changed {
                single[section].local_only = true;
            }
            assert_eq!(together.slots.blocks, single.slots.blocks);
            assert!(together.stored == single.stored && together.iter().eq(&single));
        }
    }

    #[test]
    fn many_lost_sections_change_in_one_pass() {
        let count = 1 << 21;
        let mut builder = super::Builder::new(count);
        for section in (0..count).step_by(2) {
            builder.place(section, Placement::default());
        }
        let mut placements = builder.finish();
        placements.change((0..count).skip(1).step_by(2), |placement| placement.local_only = true);
        assert!(placements.iter().enumerate().all(|(section, place)| place.local_only == (section % 2 == 1)));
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
