//! An image's sections by name and by place. An image can have thousands of
//! sections, and the inputs of a patch ask of as many.
use bald_elf_replace_elf::{Elf, Section};
use rustc_hash::FxHashMap;

/// Ranges that hold something, each with its number.
pub struct Spans {
    /// By start: (start, end, number).
    spans: Vec<(u64, u64, usize)>,
    /// How far the ranges up to each reach.
    reach: Vec<u64>,
}

impl Spans {
    pub fn new(spans: impl Iterator<Item = (u64, u64, usize)>) -> Self {
        let mut spans: Vec<_> = spans.collect();
        spans.sort_unstable();
        let reach = spans.iter().scan(0, |reach: &mut u64, span| {
            *reach = span.1.max(*reach);
            Some(*reach)
        });
        Self { reach: reach.collect(), spans }
    }

    /// The range with the lowest number that holds `at`.
    pub fn holding(&self, at: u64) -> Option<usize> {
        let after = self.spans.partition_point(|span| span.0 <= at);
        // None before a place that no earlier range reaches holds `at`.
        let holders = (0..after).rev().take_while(|&i| self.reach[i] > at);
        holders.filter(|&i| self.spans[i].1 > at).map(|i| self.spans[i].2).min()
    }

    /// Whether one range holds all of `start..end`.
    pub fn hold(&self, start: u64, end: u64) -> bool {
        let after = self.spans.partition_point(|span| span.0 <= start);
        after.checked_sub(1).is_some_and(|last| self.reach[last] >= end)
    }
}

pub struct Places<'a> {
    /// The first section of each name.
    pub names: FxHashMap<&'a [u8], usize>,
    /// The loaded sections with contents, by file offset.
    pub offsets: Spans,
    /// The loaded sections by address; an empty one is at its address too.
    pub addresses: Spans,
}

impl<'a> Places<'a> {
    pub fn new(elf: &Elf<'a>) -> Self {
        let names = elf.sections.get(elf.header.shstrndx).and_then(|section| section.bytes(elf.data));
        let name = |section: &Section| {
            let tail = names?.get(usize::try_from(section.name).ok()?..)?;
            Some(&tail[..memchr::memchr(0, tail)?])
        };
        let mut first = FxHashMap::default();
        for (index, section) in elf.sections.iter().enumerate() {
            if let Some(name) = name(section) {
                first.entry(name).or_insert(index);
            }
        }
        let loaded = || elf.sections.iter().enumerate().filter(|(_, s)| s.flags & bald_elf_types::SHF_ALLOC != 0);
        let stored = loaded().filter(|(_, section)| section.kind != bald_elf_types::SHT_NOBITS);
        Self {
            names: first,
            offsets: Spans::new(stored.map(|(i, s)| (s.offset, s.offset.saturating_add(s.size), i))),
            addresses: Spans::new(loaded().map(|(i, s)| (s.addr, s.addr.saturating_add(s.size.max(1)), i))),
        }
    }
}

#[test]
fn spans_answer_as_a_scan_does() {
    // Overlapping, nested, empty and touching ranges.
    for seed in 0..200_u64 {
        let mut state = seed * 7_919 + 1;
        let mut next = |below: u64| {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (state >> 33) % below
        };
        let ranges: Vec<_> = (0..12)
            .map(|index| {
                let start = next(40);
                (start, start + next(9), index)
            })
            .collect();
        let spans = Spans::new(ranges.iter().copied());
        for at in 0..50 {
            let first = ranges.iter().find(|range| range.0 <= at && at < range.1).map(|range| range.2);
            assert_eq!(spans.holding(at), first, "{at} in {ranges:?}");
            for end in at..at + 6 {
                let held = ranges.iter().any(|range| range.0 <= at && end <= range.1);
                assert_eq!(spans.hold(at, end), held, "{at}..{end} in {ranges:?}");
            }
        }
    }
}
