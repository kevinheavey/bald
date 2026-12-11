//! Where a re-placing patch has laid its objects out so far, which answers
//! who owns an address before the full link's record does. A patch of many
//! objects places each once and asks about each of their definitions: both
//! stay logarithmic in what is placed.
use rustc_hash::FxHashSet;
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Placed {
    /// Contributions by (start, object), to their ends.
    owners: BTreeMap<(u64, u32), u64>,
    objects: FxHashSet<u32>,
}

impl Placed {
    /// `object`'s contributions are now these (start, end) ranges.
    pub fn note(&mut self, object: u32, ranges: impl Iterator<Item = (u64, u64)>) {
        if !self.objects.insert(object) {
            self.owners.retain(|&(_, owner), _| owner != object);
        }
        self.owners.extend(ranges.map(|(start, end)| ((start, object), end)));
    }

    /// Whether the patch has laid `object` out.
    pub fn contains(&self, object: u32) -> bool {
        self.objects.contains(&object)
    }

    /// The placed object whose contribution holds `rva` (of several
    /// starting there, the first). Contributions do not overlap but for
    /// those starting at one address: the last start at or before `rva`
    /// and its equals.
    pub fn owner(&self, rva: u64) -> Option<usize> {
        let (&(start, _), _) = self.owners.range(..=(rva, u32::MAX)).next_back()?;
        (self.owners.range((start, 0)..=(start, u32::MAX)))
            .filter(|&(_, &end)| rva < end)
            .map(|(&(_, object), _)| object as usize)
            .min()
    }
}

#[cfg(test)]
mod tests {
    use super::Placed;

    #[test]
    fn owners_are_found_by_address_and_replaced_when_placed_again() {
        let mut placed = Placed::default();
        placed.note(3, [(0x3000, 0x3100), (0x1000, 0x1010)].into_iter());
        placed.note(1, [(0x2000, 0x2400), (0x1000, 0x1001)].into_iter());
        assert_eq!(placed.owner(0x1000), Some(1));
        assert_eq!(placed.owner(0x1005), Some(3));
        assert_eq!(placed.owner(0x2300), Some(1));
        assert_eq!(placed.owner(0x2400), None);
        assert_eq!(placed.owner(0x0fff), None);
        assert!(placed.contains(3) && !placed.contains(2));
        placed.note(3, [(0x5000, 0x5008)].into_iter());
        assert_eq!(placed.owner(0x3050), None);
        assert_eq!(placed.owner(0x5004), Some(3));
    }
}
