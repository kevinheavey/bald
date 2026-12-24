//! Which atom of an object holds an address, without a scan of the atoms for
//! each address: ARM relocations, stabs, hints and data-in-code entries all
//! name their targets by address, and there are several per function.

use bald_macho_ids::InputSectionId;
use bald_macho_input::{MachoObject, MachoSection};
use bald_par::Once;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

/// Bytes `first..=last` of an object's address space, and their section.
type Range = (u64, u64, InputSectionId);

/// An object with its sections (atoms) by address, sorted on the first
/// lookup. It borrows the object, so its sections cannot change meanwhile.
pub struct AtomLookup<'a> {
    object: &'a MachoObject<'a>,
    ranges: Once<Vec<Range>>,
}

impl<'a> AtomLookup<'a> {
    pub fn new(object: &'a MachoObject<'a>) -> Self {
        Self { object, ranges: Once::new() }
    }

    /// The non-empty input section (atom) holding the in-object `address`,
    /// the first of them if several do: what a scattered ARM relocation,
    /// which carries an address rather than a section ordinal, refers to.
    pub fn section_containing(&self, address: u64) -> Option<InputSectionId> {
        let ranges = self.ranges.get_or_init(|| ranges(&self.object.sections));
        let next = ranges.partition_point(|&(first, _, _)| first <= address);
        let &(_, last, section) = ranges.get(next.checked_sub(1)?)?;
        (address <= last).then_some(section)
    }
}

impl<'a> std::ops::Deref for AtomLookup<'a> {
    type Target = MachoObject<'a>;
    fn deref(&self) -> &MachoObject<'a> {
        self.object
    }
}

fn ranges(sections: &[MachoSection]) -> Vec<Range> {
    let mut ranges: Vec<Range> = (sections.iter().enumerate())
        .filter(|(_, section)| section.size > 0)
        .map(|(index, section)| {
            let last = section.addr.saturating_add(section.size - 1);
            (section.addr, last, InputSectionId::from_usize_unchecked(index))
        })
        .collect();
    ranges.sort_unstable();
    if ranges.is_sorted_by(|before, after| before.1 < after.0) { ranges } else { disjoint(&ranges) }
}

/// Sorted `ranges` that overlap, as a malformed object's can, cut so that
/// each address is in one alone: that of the section listed first.
fn disjoint(ranges: &[Range]) -> Vec<Range> {
    let mut cut: Vec<Range> = Vec::with_capacity(2 * ranges.len());
    // The sections that hold `at`, the first listed on top, and some that ended before it.
    let mut open: BinaryHeap<Reverse<(InputSectionId, u64)>> = BinaryHeap::new();
    let mut at = 0;
    for index in 0..=ranges.len() {
        let next = ranges.get(index);
        while let Some(&Reverse((section, last))) = open.peek()
            && next.is_none_or(|next| at < next.0)
        {
            if last < at {
                open.pop();
                continue;
            }
            let last = next.map_or(last, |next| last.min(next.0 - 1));
            cut.push((at, last, section));
            let Some(after) = last.checked_add(1) else { break };
            at = after;
        }
        if let Some(&(first, last, section)) = next {
            at = first;
            open.push(Reverse((section, last)));
        }
    }
    cut
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_macho_section_name::SectionName;

    fn object(ranges: &[(u64, u64)]) -> MachoObject<'static> {
        let mut object = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM);
        object.sections = (ranges.iter())
            .map(|&(addr, size)| MachoSection {
                segname: SectionName::literal("__DATA"),
                sectname: SectionName::literal("__data"),
                addr,
                size,
                offset: 0,
                align_pow2: 0,
                alignment_offset: 0,
                flags: 0,
                input_section: InputSectionId::from_usize_unchecked(0),
                relocs: Vec::new(),
                extras: None,
            })
            .collect();
        object
    }

    fn scan(object: &MachoObject<'_>, address: u64) -> Option<usize> {
        object.sections.iter().position(|section| address >= section.addr && address - section.addr < section.size)
    }

    #[test]
    fn a_lookup_finds_the_section_a_scan_finds() {
        let mut state = 1u64;
        let mut random = move |below: u64| {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % below
        };
        for round in 0..3000 {
            // Few addresses and sizes: many equal, nested, empty and touching ranges.
            let base = if round % 3 == 0 { u64::MAX - 40 } else { 0 };
            let ranges: Vec<_> = (0..random(12)).map(|_| (base + random(30), random(9))).collect();
            let object = object(&ranges);
            let lookup = AtomLookup::new(&object);
            for address in (0..=40).map(|at| base + at) {
                let found = lookup.section_containing(address).map(|section| section.index());
                assert_eq!(found, scan(&object, address), "{address:#x} in {ranges:?}");
            }
        }
    }

    /// Takes minutes with a scan for each address.
    #[test]
    fn many_atoms_out_of_address_order() {
        let count = 400_000;
        let ranges: Vec<_> = (0..count).map(|at| (4 * ((at * 7) % count), 4)).collect();
        let object = object(&ranges);
        let lookup = AtomLookup::new(&object);
        for (index, &(addr, _)) in ranges.iter().enumerate() {
            assert_eq!(lookup.section_containing(addr + 3), Some(InputSectionId::from_usize_unchecked(index)));
        }
        assert_eq!(lookup.section_containing(4 * count), None);
    }
}
