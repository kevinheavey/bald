//! Check an appended island of absolute A64 veneers. The branch and the
//! literal establish each edge. Synthetic names are checked afterwards.
use crate::{Contradiction, Error, Unsupported};
use bald_validate_elf::{Elf, Symbol};
use std::collections::BTreeMap;

pub(super) struct Tail<'a> {
    index: usize,
    base: u64,
    bytes: &'a [u8],
    entries: BTreeMap<u64, &'a [u8]>,
}

impl<'a> Tail<'a> {
    /// Only after checking the complete mapped extent, expose the
    /// independently sized prefix to ordinary placement. Account for
    /// every remaining byte and symbol in finish().
    pub fn split(image: &mut Elf<'a>, size: u64) -> Result<Self, Error> {
        let protected = image.sections.iter().any(|s| s.name == b".note.gnu.property");
        let (index, text) =
            image.sections.iter_mut().enumerate().find(|(_, s)| s.name == b".text").ok_or("missing .text")?;
        if size > text.size {
            return Err("short .text".into());
        }
        let (ordinary, bytes) = text.data.split_at(size as usize);
        if protected && !bytes.is_empty() {
            return Err(Unsupported("veneer with branch protection".into()));
        }
        text.data = ordinary;
        text.size = size;
        Ok(Self { index, base: text.addr + size, bytes, entries: BTreeMap::new() })
    }

    pub fn owns(&self, symbol: &Symbol<'_>) -> bool {
        symbol.section == self.index && symbol.value >= self.base
    }

    pub fn claim(&mut self, at: u64, name: &'a [u8], target: u64) -> Result<(), Error> {
        let stub = at
            .checked_sub(self.base)
            .and_then(|off| usize::try_from(off).ok())
            .and_then(|off| self.bytes.get(off..))
            .and_then(|b| b.get(..16))
            .ok_or("branch outside veneer island")?;
        // LDR X16, [PC, #8] followed by BR X16. X16 is the ABI scratch
        // register. BR preserves the original BL's return address.
        if stub[..4] != 0x5800_0050_u32.to_le_bytes() || stub[4..8] != 0xd61f_0200_u32.to_le_bytes() {
            return Err(Contradiction(format!("wrong veneer instructions at {at:#x}")));
        }
        if stub[8..] != target.to_le_bytes() {
            return Err(Contradiction(format!("veneer at {at:#x}, expected target {target:#x}")));
        }
        if self.entries.insert(at, name).is_some_and(|prior| prior != name) {
            return Err(Unsupported("shared veneer for aliases".into()));
        }
        Ok(())
    }

    pub fn finish(&self, image: &Elf<'_>) -> Result<usize, Error> {
        let used = self.entries.len() * 16;
        // The unaligned case can use packed veneers, or one word
        // of zero fill on either side of an eight-aligned island.
        let mut start = self.base;
        if self.bytes.len() != used {
            if used == 0
                || !self.base.is_multiple_of(4)
                || self.base.is_multiple_of(8)
                || self.bytes.len() != used + 8
                || !self.bytes.starts_with(&[0; 4])
                || !self.bytes.ends_with(&[0; 4])
            {
                return Err("unexplained veneer bytes".into());
            }
            start += 4;
        }
        let mut markers = BTreeMap::new();
        for (i, (&address, &name)) in self.entries.iter().enumerate() {
            if address != start + i as u64 * 16 {
                return Err("overlapping or unclaimed veneer".into());
            }
            markers.insert((address, 2, 16), name);
            markers.insert((address, 0, 0), b"$x");
            markers.insert((address + 8, 0, 0), b"$d");
        }
        for s in image.symbols.iter().filter(|s| self.owns(s)) {
            let name = if s.kind == 2 { s.name.strip_prefix(b"__AArch64AbsLongThunk_") } else { Some(s.name) };
            if s.bind != 0 || s.vis != 0 || name.is_none() || markers.remove(&(s.value, s.kind, s.size)) != name {
                return Err("unexpected veneer symbol".into());
            }
        }
        if !markers.is_empty() {
            return Err("missing veneer symbol".into());
        }
        Ok(self.entries.len())
    }
}
