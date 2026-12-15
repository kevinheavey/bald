//! Find distinct naturally aligned constants in the output pool.
//! The proof of membership never uses the displacement that refers to an atom.
use crate::{Error, SectionId, flags};
use bald_validate_elf::{Elf, Section};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Fixed<'a> {
    widths: BTreeSet<u64>,
    unique: BTreeSet<&'a [u8]>,
    pub atoms: BTreeMap<SectionId, BTreeMap<u64, &'a [u8]>>,
    pub locations: BTreeMap<&'a [u8], u64>,
}

impl<'a> Fixed<'a> {
    /// When a zero-filled constant is indistinguishable from normal
    /// alignment fill, a uniquely named object can propose its position.
    /// No instruction or other dependent field is read for this purpose.
    pub fn collect_constants(
        &self,
        copies: &mut bald_validate_pool::Copies<'a>,
        objects: &[Elf<'a>],
        image: &Elf<'_>,
        output: usize,
    ) -> Result<(), Error> {
        for (&(file, section), atoms) in &self.atoms {
            let align = objects[file].sections[section].align;
            for (&offset, &data) in atoms {
                copies.record_constant(data, align, (file, section), offset);
            }
        }
        // Looking up every anonymous zero separately in a large final
        // symbol table would rescan the whole table for each occurrence.
        let mut wanted = BTreeMap::new();
        for (file, obj) in objects.iter().enumerate() {
            for s in obj.symbols.iter().filter(|s| s.kind == 1) {
                let Some(&data) = self.atoms.get(&(file, s.section)).and_then(|atoms| atoms.get(&s.value)) else {
                    continue;
                };
                if data.len() as u64 == s.size && data.iter().all(|&b| b == 0) {
                    wanted.insert((s.name, s.size), (data, None, false));
                }
            }
        }
        if wanted.is_empty() {
            return Ok(());
        }
        for s in image.symbols.iter().filter(|s| s.section == output && s.kind == 1) {
            if let Some((_, address, duplicate)) = wanted.get_mut(&(s.name, s.size)) {
                *duplicate |= address.replace(s.value).is_some();
            }
        }
        for (data, address, duplicate) in wanted.into_values() {
            if let (Some(va), false) = (address, duplicate) {
                copies.propose_zero(data, va)?;
            }
        }
        Ok(())
    }

    pub fn zeroes(&self) -> impl Iterator<Item = &'a [u8]> + '_ {
        self.unique.iter().copied().filter(|data| data.iter().all(|&b| b == 0))
    }

    pub fn uniform(&self, width: u64) -> bool {
        self.widths.len() == 1 && self.widths.contains(&width)
    }

    pub fn add(&mut self, id: SectionId, s: &Section<'a>, live: bool, gc: bool) -> Result<(), Error> {
        let width = s.entsize;
        if !(s.name == b".rodata" || s.name.starts_with(b".rodata.") || (s.name == crate::SEPARATE && width == 32))
            || flags(s, gc) != 0x12
            || s.kind != 1
            || (s.link, s.info) != (0, 0)
            || !matches!(width, 2 | 4 | 8 | 16 | 32)
            || !s.align.is_power_of_two()
            || (live && s.align != width && s.name == crate::SEPARATE)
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
    pub fn ranges(&mut self, out: &Section<'_>, plain: u64) -> Result<Option<BTreeMap<u64, u64>>, Error> {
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
                self.locations.clear();
                return Ok(None);
            }
            end = at + width;
        }
        Ok(Some(ranges))
    }

    pub fn check_separate(&mut self, image: &bald_validate_elf::Elf<'_>, gc: bool) -> Result<Option<usize>, Error> {
        let mut matches = image.sections.iter().enumerate().filter(|(_, s)| s.name == crate::SEPARATE);
        match (self.atoms.is_empty(), matches.next()) {
            (true, None) => Ok(None),
            (false, Some((i, out)))
                if matches.next().is_none()
                    && out.kind == 1
                    && (out.link, out.info) == (0, 0)
                    && flags(out, gc) == 0x12
                    && out.entsize == 32
                    && out.align == 32
                    && out.addr.is_multiple_of(32)
                    && out.size == out.data.len() as u64
                    && out.addr.checked_add(out.size).is_some()
                    && self.unique.len().checked_mul(32) == Some(out.data.len()) =>
            {
                self.ranges(out, 0)?.ok_or_else(|| Error::Unsupported("ambiguous separate constants".into()))?;
                Ok(Some(i))
            }
            _ => Err(Error::Contradiction("wrong separate rodata.cst32 pool".into())),
        }
    }
}
