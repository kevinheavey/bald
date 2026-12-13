//! Find distinct naturally aligned constants in the output pool.
//! The proof of membership never uses the displacement that refers to an atom.
use crate::{Error, SectionId, flags};
use bald_validate_elf::Section;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Fixed<'a> {
    widths: BTreeSet<u64>,
    unique: BTreeSet<&'a [u8]>,
    pub atoms: BTreeMap<SectionId, BTreeMap<u64, &'a [u8]>>,
    pub locations: BTreeMap<&'a [u8], u64>,
}

impl<'a> Fixed<'a> {
    pub fn add(&mut self, id: SectionId, s: &Section<'a>, live: bool, gc: bool) -> Result<(), Error> {
        let width = s.entsize;
        if !(s.name == b".rodata" || s.name.starts_with(b".rodata."))
            || flags(s, gc) != 0x12
            || s.kind != 1
            || !matches!(width, 2 | 4 | 8 | 16 | 32)
            || s.align != width
            || !s.size.is_multiple_of(width)
            || s.data.len() as u64 != s.size
        {
            return Err(Error::Unsupported(format!("input {id:?}: fixed mergeable constant format")));
        }
        if !live || s.size == 0 {
            return Ok(());
        }
        self.widths.insert(width);
        let atoms = self.atoms.entry(id).or_default();
        for (i, atom) in s.data.chunks(width as usize).enumerate() {
            atoms.insert(i as u64 * width, atom);
            self.unique.insert(atom);
        }
        Ok(())
    }

    /// One exact aligned occurrence per distinct constant. Do not select
    /// between multiple candidates using the instruction's displacement.
    /// The caller checks all gaps against strings and alignment padding.
    pub fn ranges(&mut self, out: &Section<'_>, plain: u64) -> Result<BTreeMap<u64, u64>, Error> {
        let mut ranges = BTreeMap::new();
        let mut ambiguous = false;
        for &width in &self.widths {
            let start = plain
                .checked_next_multiple_of(width)
                .filter(|&n| n <= out.size)
                .ok_or_else(|| Error::Contradiction("short constant pool".into()))?;
            if out.align < width || !out.addr.is_multiple_of(width) {
                return Err(Error::Contradiction("misaligned constant pool".into()));
            }
            for (i, data) in out.data[start as usize..].chunks_exact(width as usize).enumerate() {
                let Some(&atom) = self.unique.get(data) else { continue };
                let at = start + i as u64 * width;
                ambiguous |= self.locations.insert(atom, out.addr + at).is_some();
                if ranges.insert(at, width).is_some() {
                    ambiguous = true;
                }
            }
        }
        if self.locations.len() != self.unique.len() {
            return Err(Error::Contradiction("missing aligned constant".into()));
        }
        let mut end = plain;
        for (&at, &width) in &ranges {
            if ambiguous || at < end {
                return Err(Error::Unsupported("ambiguous or overlapping constant locations".into()));
            }
            end = at + width;
        }
        Ok(ranges)
    }
}
