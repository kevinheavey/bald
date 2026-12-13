//! Check a dense tail of unique, naturally aligned fixed-width constants.
//! The proof of membership never uses the displacement that refers to an atom.
use crate::{Error, SectionId, flags};
use bald_validate_elf::Section;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Fixed<'a> {
    width: Option<u64>,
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
        if *self.width.get_or_insert(width) != width {
            return Err(Error::Unsupported("mixed constant widths".into()));
        }
        let atoms = self.atoms.entry(id).or_default();
        for (i, atom) in s.data.chunks(width as usize).enumerate() {
            atoms.insert(i as u64 * width, atom);
            self.unique.insert(atom);
        }
        Ok(())
    }

    /// Return the prefix still to be checked as ordinary data and strings.
    pub fn prefix<'b>(
        &mut self,
        out: &Section<'b>,
        plain: u64,
        strings: bool,
        empty: bool,
        gc: bool,
    ) -> Result<Section<'b>, Error> {
        let Some(width) = self.width else { return Ok(*out) };
        let bytes = (self.unique.len() as u64)
            .checked_mul(width)
            .ok_or_else(|| Error::Unsupported("constant pool size".into()))?;
        let start = out
            .size
            .checked_sub(bytes)
            .filter(|&n| n >= plain)
            .ok_or_else(|| Error::Contradiction("short constant pool".into()))?;
        if out.kind != 1
            || out.align < width
            || !out.addr.is_multiple_of(width)
            || !start.is_multiple_of(width)
            || out.size != out.data.len() as u64
            || out.addr.checked_add(out.size).is_none()
            || !matches!((flags(out, gc), out.entsize), (2, 0))
        {
            return Err(Error::Contradiction("constant pool metadata or extent".into()));
        }
        let (prefix, tail) = out.data.split_at(start as usize);
        for (i, value) in tail.chunks(width as usize).enumerate() {
            let at = start + i as u64 * width;
            let &atom =
                self.unique.get(value).ok_or_else(|| Error::Contradiction(format!("unknown constant at {at:#x}")))?;
            if self.locations.insert(atom, out.addr + at).is_some() {
                return Err(Error::Contradiction(format!("duplicate constant at {at:#x}")));
            }
        }
        let mut end = plain;
        if strings {
            if empty {
                return Err(Error::Unsupported("ambiguous empty strings before constant pool".into()));
            }
            // A nonempty string ends one byte after the last nonzero byte.
            end = prefix[plain as usize..]
                .iter()
                .rposition(|&b| b != 0)
                .map(|n| plain + n as u64 + 2)
                .ok_or_else(|| Error::Contradiction("missing strings before constants".into()))?;
        }
        if end.checked_next_multiple_of(width) != Some(start) || prefix[end as usize..].iter().any(|&b| b != 0) {
            return Err(Error::Contradiction("invalid padding before constant pool".into()));
        }
        Ok(Section { data: &prefix[..end as usize], size: end, ..*out })
    }
}
