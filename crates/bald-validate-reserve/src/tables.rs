//! A new import can move four loader tables to the top of the spare
//! read-only load while the original tables remain mapped. The old bytes
//! are justified only by a checked initial image. The loader's actual
//! addresses and all live records are checked by the client validator.
use crate::{Elf, Error, Section, Segment, Unsupported, capacities, end, unique};

/// The only cold ranges needed to account for a relocated table set.
pub struct Initial {
    start: u64,
    data: Box<[u8]>,
    rela: u64,
    rela_size: u64,
    pub(super) capacities: [u64; 3],
}

pub fn retain(elf: &Elf<'_>, image: &[u8]) -> Result<Option<Initial>, Error> {
    let Some(hash) = unique(elf, b".gnu.hash")? else { return Ok(None) };
    let Some(needs) = unique(elf, b".gnu.version_r")? else { return Ok(None) };
    let Some(rela) = unique(elf, b".rela.dyn")? else { return Ok(None) };
    let mut at = end(hash.offset, hash.size)?;
    for (name, align) in [(b".dynsym".as_slice(), 8), (b".dynstr", 1), (b".gnu.version", 2)] {
        let Some(s) = unique(elf, name)? else { return Ok(None) };
        if s.addr != s.offset || at.checked_next_multiple_of(align) != Some(s.addr) {
            return Ok(None);
        }
        at = end(s.offset, s.size)?;
    }
    if at.checked_next_multiple_of(8) != Some(needs.addr)
        || hash.addr != hash.offset
        || needs.addr != needs.offset
        || rela.addr != rela.offset
    {
        return Ok(None);
    }
    let data = image.get(hash.offset as usize..needs.offset as usize).ok_or("short cold dynamic tables")?;
    Ok(Some(Initial {
        start: hash.addr,
        data: data.into(),
        rela: rela.addr,
        rela_size: rela.size,
        capacities: capacities(elf)?,
    }))
}

pub fn moved<'a>(elf: &Elf<'_>, image: &[u8], initial: Option<&'a Initial>) -> Result<Option<&'a Initial>, Error> {
    let Some(extra) = unique(elf, b".bald.rodata")? else { return Ok(None) };
    let Some(symbols) = unique(elf, b".dynsym")? else { return Ok(None) };
    if symbols.addr < extra.addr {
        return Ok(None);
    }
    let old = initial.ok_or_else(|| Unsupported("moved loader tables need a checked initial link".into()))?;
    let limit = end(old.start, old.data.len() as u64)?;
    if image.get(old.start as usize..limit as usize) != Some(old.data.as_ref()) {
        return Err("retired dynamic tables changed".into());
    }
    if unique(elf, b".gnu.version_r")?.is_none_or(|s| s.addr != limit)
        || unique(elf, b".rela.dyn")?.is_none_or(|s| s.addr != old.rela)
    {
        return Err("missing original version or relocation table anchor".into());
    }
    Ok(Some(old))
}

impl Initial {
    /// Account for exactly the retired tables before the unmoved version needs.
    pub fn after_tables(&self, p: &Segment, cursor: u64, needs: &Section<'_>) -> Result<u64, Error> {
        if p.vaddr != 0
            || p.offset != 0
            || cursor.checked_next_multiple_of(8) != Some(self.start)
            || end(self.start, self.data.len() as u64)? != needs.addr
        {
            return Err("unexplained retired loader table placement".into());
        }
        Ok(needs.addr)
    }

    pub fn remaining(&self, rela: &Section<'_>) -> Result<u64, Error> {
        let capacity = end(end(self.rela_size, self.rela_size)?, 0x10000)?;
        if rela.addr != self.rela || rela.size <= self.rela_size {
            return Err("expected grown dynamic relocation table".into());
        }
        capacity.checked_sub(rela.size).ok_or("dynamic relocation table exceeds initial space".into())
    }
}

/// Each active table has a 16-aligned reservation growing down from the
/// end of the read-only load. Check both file and virtual addresses, then
/// require zeros in every unused interval, including above the last table.
pub(super) fn extensions(p: &Segment, spare: &Section<'_>, image: &[u8], extra: &[&Section<'_>]) -> Result<(), Error> {
    let expected = [
        (b".dynsym".as_slice(), 11, 8),
        (b".dynstr", 3, 1),
        (b".gnu.hash", 0x6fff_fff6, 8),
        (b".gnu.version", 0x6fff_ffff, 2),
    ];
    if extra.len() != expected.len() {
        return Err("incomplete moved loader tables".into());
    }
    let zero = |from: u64, to: u64| -> Result<(), Error> {
        if image.get(from as usize..to as usize).is_none_or(|bytes| bytes.iter().any(|&v| v != 0)) {
            return Err("unexplained bytes in loader table reserve".into());
        }
        Ok(())
    };
    let mut tail = p.filesz;
    for (s, (name, kind, align)) in extra.iter().rev().zip(expected) {
        let cap = end(end(s.size, s.size)?, 0x10000)?;
        let offset = tail.checked_sub(cap).ok_or("moved loader table overflow")? & !15;
        if s.size == 0
            || (s.name, s.kind, s.flags, s.align) != (name, kind, 2, align)
            || (s.offset, s.addr) != (end(p.offset, offset)?, end(p.vaddr, offset)?)
        {
            return Err("invalid moved loader table".into());
        }
        zero(end(s.offset, s.size)?, end(p.offset, tail)?)?;
        tail = offset;
    }
    zero(end(spare.offset, spare.size)?, end(p.offset, tail)?)
}
