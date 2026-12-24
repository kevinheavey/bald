//! Where the names past eight bytes are, by section.

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SectionName {
    pub start: usize,
    pub end: usize,
}

/// The long names, in section order. With MinGW's `-ffunction-sections` most
/// sections have one and planning asks for each many times, so a name is
/// found by counting those before it, not by searching.
#[derive(Clone, Default)]
pub struct LongNames {
    /// For each 64 sections, which of them have a long name and how many
    /// sections before them do.
    blocks: Vec<(u64, u32)>,
    names: Vec<SectionName>,
}

impl LongNames {
    /// Whether the section has a long name, and how many before it do.
    #[inline]
    fn rank(&self, section: usize) -> Option<(bool, usize)> {
        let &(long, before) = self.blocks.get(section / 64)?;
        let bit = 1u64 << (section % 64);
        Some((long & bit != 0, before as usize + (long & (bit - 1)).count_ones() as usize))
    }
    #[inline]
    pub fn get(&self, section: usize) -> Option<SectionName> {
        let (long, at) = self.rank(section)?;
        if long { self.names.get(at).copied() } else { None }
    }
    /// Give the section this long name, in place of any it has.
    pub fn set(&mut self, section: usize, name: SectionName) {
        let block = section / 64;
        if block >= self.blocks.len() {
            self.blocks.resize(block + 1, (0, self.names.len() as u32));
        }
        let (long, at) = self.rank(section).expect("the block was just made");
        if long {
            self.names[at] = name;
            return;
        }
        // Parsing sets them in order.
        if at == self.names.len() {
            self.names.push(name)
        } else {
            self.names.insert(at, name)
        }
        self.blocks[block].0 |= 1 << (section % 64);
        for (_, before) in &mut self.blocks[block + 1..] {
            *before += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_set_in_any_order_are_found_by_section() {
        let name = |section: usize, end| SectionName { start: section, end };
        let mut long = LongNames::default();
        let sections = [200, 0, 63, 64, 5, 127, 128, 199, 65, 1];
        for (done, &section) in sections.iter().enumerate() {
            long.set(section, name(section, 1));
            for other in 0..300 {
                let set = sections[..=done].contains(&other);
                assert_eq!(long.get(other), set.then(|| name(other, 1)), "{other} after {section}");
            }
        }
        long.set(64, name(64, 2));
        assert_eq!(long.get(64), Some(name(64, 2)));
        assert_eq!(long.get(65), Some(name(65, 1)));
    }
}
