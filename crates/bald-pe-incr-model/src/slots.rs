//! An object's slots by address.
use crate::{OutputState, SectionState};
use std::cell::{Cell, OnceCell};

/// Finds the slot of an object's that holds an address: one reaching over it, else
/// an empty one at it (an empty section and the next share an address).
pub struct Slots<'a> {
    outputs: &'a [OutputState],
    sections: &'a [SectionState],
    /// How many addresses were looked for in all `sections`.
    asked: Cell<u32>,
    sorted: OnceCell<Option<Sorted>>,
}

struct Sorted {
    /// (start, end, index) of those with room.
    full: Vec<(u64, u64, usize)>,
    /// (start, index) of the empty ones.
    empty: Vec<(u64, usize)>,
}

impl<'a> Slots<'a> {
    #[inline]
    pub fn new(outputs: &'a [OutputState], sections: &'a [SectionState]) -> Self {
        Self { outputs, sections, asked: Cell::new(0), sorted: OnceCell::new() }
    }

    fn start(&self, slot: &SectionState) -> u64 {
        self.outputs[slot.out as usize].rva + slot.off
    }

    pub fn at(&self, rva: u64) -> Option<&'a SectionState> {
        // Most edits ask for a few addresses or none: less work than sorting.
        if self.asked.get() >= 8
            && let Some(Sorted { full, empty }) = self.sorted.get_or_init(|| self.sort())
        {
            let last = full.partition_point(|slot| slot.0 <= rva).checked_sub(1).map(|at| full[at]);
            let index = last.filter(|slot| rva < slot.1).map(|slot| slot.2).or_else(|| {
                let first = empty.get(empty.partition_point(|slot| slot.0 < rva))?;
                (first.0 == rva).then_some(first.1)
            });
            return index.map(|index| &self.sections[index]);
        }
        self.asked.set(self.asked.get().saturating_add(1));
        let reaches = |s: &&SectionState| (self.start(s)..self.start(s) + s.capacity).contains(&rva);
        let mut sections = self.sections.iter();
        sections.find(reaches).or_else(|| self.sections.iter().find(|s| s.capacity == 0 && self.start(s) == rva))
    }

    /// Nothing if two of them overlap, where the first in the object's order counts.
    fn sort(&self) -> Option<Sorted> {
        let (mut full, mut empty) = (Vec::new(), Vec::new());
        for (index, slot) in self.sections.iter().enumerate() {
            let start = self.start(slot);
            match slot.capacity {
                0 => empty.push((start, index)),
                capacity => full.push((start, start + capacity, index)),
            }
        }
        full.sort_unstable();
        empty.sort_unstable();
        full.windows(2).all(|pair| pair[0].1 <= pair[1].0).then_some(Sorted { full, empty })
    }
}

/// The furthest end of the `ranges` that start at an address or before it, 0 without any.
pub fn furthest(mut ranges: Vec<(u64, u64)>) -> impl Fn(u64) -> u64 {
    ranges.sort_unstable();
    let mut end = 0;
    for range in &mut ranges {
        end = end.max(range.1);
        range.1 = end;
    }
    move |at| ranges.partition_point(|range| range.0 <= at).checked_sub(1).map_or(0, |last| ranges[last].1)
}

#[cfg(test)]
mod tests {
    use super::{Slots, furthest};
    use crate::{OutputState, SectionState};

    fn random(state: &mut u64, limit: u64) -> u64 {
        *state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        (*state >> 33) % limit
    }

    #[test]
    fn many_addresses_find_the_slots_that_few_find() {
        let output = |rva| OutputState {
            name: Vec::new(),
            chars: 0,
            rva,
            file_off: 0,
            size: 0,
            raw: 0,
            reserve: (0, 0),
            cursor: 0,
        };
        let outputs = [output(16), output(80)];
        let (mut seed, mut disjoint) = (1, 0);
        for case in 0..2000 {
            let mut sections = Vec::new();
            // Slots one after another with empty ones between, twice there now and then, and sometimes overlapping.
            let mut ends = [0, 0];
            for _ in 0..random(&mut seed, 14) {
                let out = random(&mut seed, 2) as usize;
                let back = if case % 4 == 0 { random(&mut seed, 3).min(ends[out]) } else { 0 };
                let (off, capacity) = (ends[out] + random(&mut seed, 2) - back.min(ends[out]), random(&mut seed, 4));
                ends[out] = off + capacity;
                sections.push(SectionState { key: Vec::new(), out: out as u32, off, len: 0, capacity });
            }
            (1..sections.len()).rev().for_each(|i| sections.swap(i, random(&mut seed, i as u64 + 1) as usize));
            let many = Slots::new(&outputs, &sections);
            (0..8).for_each(|_| _ = many.at(0));
            for rva in 0..140 {
                let one = Slots::new(&outputs, &sections).at(rva);
                assert!(std::ptr::eq(
                    one.map_or(std::ptr::null(), std::ptr::from_ref),
                    many.at(rva).map_or(std::ptr::null(), std::ptr::from_ref)
                ));
            }
            disjoint += usize::from(many.sorted.get().unwrap().is_some());
        }
        assert!((1500..1990).contains(&disjoint), "{disjoint}");
    }

    #[test]
    fn the_furthest_end_is_that_of_any_range_before() {
        let mut seed = 5;
        for _ in 0..500 {
            let ranges: Vec<(u64, u64)> = (0..random(&mut seed, 6))
                .map(|_| {
                    let start = random(&mut seed, 20);
                    (start, start + random(&mut seed, 9))
                })
                .collect();
            let reach = furthest(ranges.clone());
            for at in 0..30 {
                let slow = ranges.iter().filter(|range| range.0 <= at).map(|range| range.1).max();
                assert_eq!(reach(at), slow.unwrap_or(0));
            }
        }
    }
}
