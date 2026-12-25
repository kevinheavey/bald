use crate::MapLayout;
use bald_layout_merge_types::OutputSectionId;
use std::collections::BTreeSet;

/// The first output section, in map order, that holds each address. Those
/// that the program does not load all start at zero, so they overlap.
pub struct Outputs<'a> {
    order: &'a [OutputSectionId],
    /// From each address on, the position of the section in `order`.
    from: Vec<(u64, Option<usize>)>,
}

impl<'a> Outputs<'a> {
    pub fn new(layout: MapLayout<'a, '_>) -> Self {
        let range = |id: OutputSectionId| {
            let section = &layout.outsecs[id];
            (section.addr, section.addr.saturating_add(section.size))
        };
        Self::of(layout.order, range)
    }

    fn of(order: &'a [OutputSectionId], range: impl Fn(OutputSectionId) -> (u64, u64)) -> Self {
        let mut edges = Vec::with_capacity(2 * order.len());
        for (position, &id) in order.iter().enumerate() {
            let (start, end) = range(id);
            if start < end {
                edges.extend([(start, position, true), (end, position, false)]);
            }
        }
        edges.sort_unstable();
        let mut open = BTreeSet::new();
        let mut from = Vec::new();
        for same in edges.chunk_by(|a, b| a.0 == b.0) {
            for &(_, position, starts) in same {
                if starts {
                    open.insert(position);
                } else {
                    open.remove(&position);
                }
            }
            from.push((same[0].0, open.first().copied()));
        }
        Self { order, from }
    }

    pub fn at(&self, address: u64) -> Option<OutputSectionId> {
        let next = self.from.partition_point(|&(from, _)| from <= address);
        Some(self.order[self.from[next.checked_sub(1)?].1?])
    }
}

#[cfg(test)]
mod tests {
    use super::Outputs;
    use bald_layout_merge_types::OutputSectionId;

    #[test]
    fn the_first_section_in_order_holds_a_shared_address() {
        let mut state = 1u64;
        let mut random = |below: u64| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) % below
        };
        for count in (0..40).flat_map(|count| [count; 20]) {
            let ranges: Vec<_> =
                (0..count).map(|_| (random(30), random(9))).map(|(start, size)| (start, start + size)).collect();
            let mut order: Vec<_> = (0..count as u32).map(OutputSectionId::from_u32).collect();
            for at in 0..order.len() {
                order.swap(at, random(count) as usize);
            }
            let outputs = Outputs::of(&order, |id| ranges[id.index()]);
            for address in 0..45 {
                let first = |id: &&OutputSectionId| (ranges[id.index()].0..ranges[id.index()].1).contains(&address);
                assert_eq!(outputs.at(address), order.iter().find(first).copied(), "{ranges:?} {address}");
            }
        }
    }
}
