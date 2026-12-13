//! Match allocated sections by exact name. Suffixes remain distinct until
//! a later final link. Derive concatenation and padding from input order.
use crate::{Coverage, Error, Place};
use bald_validate_elf::{Elf, Section};
use bald_validate_placement::ordinary::{code_alignment_padding, family};
use std::collections::{BTreeMap, BTreeSet};

fn ordinary(s: &Section<'_>) -> bool {
    if s.link != 0 || s.info != 0 || s.entsize != 0 {
        return false;
    }
    let class = if s.name == b".eh_frame" { b".rodata".as_slice() } else { family(s.name).unwrap_or_default() };
    matches!(
        (class, s.kind, s.flags),
        (b".text", 1, 6) | (b".rodata", 1, 2) | (b".data" | b".data.rel.ro", 1, 3) | (b".bss", 8, 3)
    )
}

fn table(s: &Section<'_>, elf: &Elf<'_>, seen: &mut BTreeSet<usize>) -> bool {
    let Some(target) = elf.sections.get(s.info) else { return false };
    s.flags == 64
        && s.align == 8
        && s.offset.is_multiple_of(8)
        && s.size != 0
        && seen.insert(s.info)
        && s.name.strip_prefix(b".rela") == Some(target.name)
        && target.kind == 1
        && ordinary(target)
}

pub(super) fn final_tables(elf: &Elf<'_>) -> Result<(), Error> {
    let mut seen = BTreeSet::new();
    if elf.sections.iter().any(|s| s.kind == 4 && !table(s, elf, &mut seen)) {
        return Err(Error::Contradiction("invalid retained relocation table".into()));
    }
    Ok(())
}

// The reader already checks the ELF null row, table boundaries, symbol
// indices, RELA sizes and each sh_link. Also exclude sections with behavior
// beyond ordinary concatenation and relocations into ignored metadata.
pub(super) fn profile(elf: &Elf<'_>) -> Result<(), String> {
    if elf.kind != 1 || elf.entry != 0 || !elf.segments.is_empty() || elf.sections.is_empty() {
        return Err("expected ET_REL without program headers".into());
    }
    let mut tables = BTreeSet::new();
    let mut metadata = BTreeSet::new();
    for (idx, s) in elf.sections.iter().enumerate().skip(1) {
        let valid = match (s.kind, s.flags) {
            (2, 0) => s.name == b".symtab" && s.align == 8,
            (3, 0) => matches!(s.name, b".strtab" | b".shstrtab") && metadata.insert(s.name),
            (4, 64) => table(s, elf, &mut tables),
            (1, 0) => s.name == b".note.GNU-stack" && s.size == 0 && metadata.insert(s.name),
            (1, 48) => s.name == b".comment" && s.entsize == 1 && metadata.insert(s.name),
            _ => s.addr == 0 && ordinary(s),
        };
        if !valid || s.kind != 8 && s.size != 0 && !s.offset.is_multiple_of(s.align.max(1)) {
            return Err(format!("invalid or unsupported section {idx} {:?}", String::from_utf8_lossy(s.name)));
        }
    }
    Ok(())
}

#[derive(Default)]
struct Extent {
    index: usize,
    used: u64,
    align: u64,
}

pub(super) struct Layout<'a>(BTreeMap<&'a [u8], Extent>);

impl<'a> Layout<'a> {
    pub(super) fn new(out: &Elf<'a>) -> Result<Self, Error> {
        let mut sections = BTreeMap::new();
        for (index, s) in out.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0) {
            if sections.insert(s.name, Extent { index, ..Extent::default() }).is_some() {
                return Err(Error::Contradiction(format!("duplicate output section {index}")));
            }
        }
        Ok(Self(sections))
    }

    pub(super) fn place(
        &mut self,
        obj: &Elf<'_>,
        out: &Elf<'_>,
        coverage: &mut Coverage,
    ) -> Result<Vec<Option<Place>>, Error> {
        let mut places = vec![None; obj.sections.len()];
        for (idx, s) in obj.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0) {
            let name = String::from_utf8_lossy(s.name);
            let e = self
                .0
                .get_mut(s.name)
                .ok_or_else(|| Error::Contradiction(format!("missing output section {name:?}")))?;
            let dest = out.sections[e.index];
            let align = s.align.max(1);
            let offset = e
                .used
                .checked_next_multiple_of(align)
                .ok_or_else(|| Error::Unsupported("section alignment overflow".into()))?;
            if (s.flags, s.kind) != (dest.flags, dest.kind) || offset > dest.size || s.size > dest.size - offset {
                return Err(Error::Contradiction(format!("wrong attributes or truncated output section {name:?}")));
            }
            if s.kind != 8 {
                let gap = &dest.data[e.used as usize..offset as usize];
                let ok = if s.flags & 4 != 0 { code_alignment_padding(gap) } else { gap.iter().all(|&b| b == 0) };
                if !ok {
                    return Err(Error::Contradiction(format!("invalid alignment padding in {name:?}")));
                }
                // Compare even bytes underneath retained relocation fields.
                if &dest.data[offset as usize..(offset + s.size) as usize] != s.data {
                    return Err(Error::Contradiction(format!("changed contribution bytes in {name:?} at {offset:#x}")));
                }
            }
            places[idx] = Some(Place { section: e.index, offset });
            e.used = offset + s.size;
            e.align = e.align.max(align);
            coverage.sections += usize::from(s.size != 0);
            coverage.bytes = coverage
                .bytes
                .checked_add(s.size)
                .ok_or_else(|| Error::Unsupported("input byte count overflow".into()))?;
        }
        Ok(places)
    }

    pub(super) fn finish(self, out: &Elf<'_>) -> Result<Vec<Option<Place>>, Error> {
        let mut identity = vec![None; out.sections.len()];
        for (name, e) in self.0 {
            let dest = out.sections[e.index];
            if (dest.size, dest.align) != (e.used, e.align) || e.align == 0 {
                return Err(Error::Contradiction(format!(
                    "wrong extent or alignment for {:?}",
                    String::from_utf8_lossy(name)
                )));
            }
            identity[e.index] = Some(Place { section: e.index, offset: 0 });
        }
        Ok(identity)
    }
}
