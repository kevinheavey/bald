//! A new import can move four loader tables to the top of the spare
//! read-only load while the original tables remain mapped. The old bytes
//! are justified only by a checked initial image. The loader's actual
//! addresses and all live records are checked by the client validator.
use crate::{Elf, Error, Section, Segment, Unsupported, capacities, end, unique};

// Removed rows can remain mapped just beyond the new table end.
struct Header {
    address: u64,
    offset: u64,
    rows: Box<[u8]>,
}

// The first size determines the reservation. A later shrink overwrites
// just the active prefix and leaves previously published rows mapped.
struct Reservation {
    size: u64,
    offset: u64,
    written: Box<[u8]>,
}

// The ordinary symbol table starts immediately after the spare loads.
// If it outgrows its original file space it may be appended instead.
struct Symbols {
    base: u64,
    offset: u64,
    size: u64,
    file_end: u64,
}

/// Keep the cold ranges and previously written extents of moved tables.
pub struct Initial {
    pub tls: Option<crate::tls::Template>,
    header: Option<Header>,
    start: u64,
    data: Box<[u8]>,
    rela: u64,
    rela_size: u64,
    pub(super) capacities: [u64; 3],
    allocated: Option<[Reservation; 4]>,
    symbols: Option<Symbols>,
    got: Option<(u64, u64)>,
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
    // A versioned DSO can place its definitions before the requirements.
    // Keep both boundaries exact so an unrelated gap cannot justify TLS history.
    if let Some(defs) = unique(elf, b".gnu.version_d")?
        && defs.addr < needs.addr
    {
        if defs.addr != defs.offset
            || !matches!(defs.align, 4 | 8)
            || at.checked_next_multiple_of(defs.align) != Some(defs.addr)
        {
            return Ok(None);
        }
        at = end(defs.offset, defs.size)?;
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
        tls: crate::tls::retain(elf, image)?,
        header: unique(elf, b".eh_frame_hdr")?.map(|s| Header {
            address: s.addr,
            offset: s.offset,
            rows: s.data.into(),
        }),
        start: hash.addr,
        data: data.into(),
        rela: rela.addr,
        rela_size: rela.size,
        capacities: capacities(elf)?,
        symbols: None,
        got: unique(elf, b".got")?.map(|s| (s.addr, s.size)),
        allocated: None,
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
    /// The next edit may retire loader tables or frame search rows
    /// modified in this publication. Keep cold bounds and stage the
    /// current bytes until the caller has verified the entire image.
    pub fn next_shared(&self, elf: &Elf<'_>, image: &[u8]) -> Result<Self, Error> {
        let bytes = |offset: u64, size: usize| {
            image.get(offset as usize..).and_then(|b| b.get(..size)).map(Box::from).ok_or("truncated prior table")
        };
        let header = match &self.header {
            Some(h) => Some(Header { address: h.address, offset: h.offset, rows: bytes(h.offset, h.rows.len())? }),
            None => None,
        };
        // Each table gets its reservation exactly once. A later edit
        // can resize the contents without moving the other three.
        let symbols = crate::required(elf, b".dynsym")?;
        let allocated = if symbols.addr >= crate::required(elf, b".bald.rodata")?.addr {
            let reserve = |i: usize, s: Section<'_>| -> Result<Reservation, Error> {
                let old = self.allocated.as_ref().map(|tables| &tables[i]);
                let size = old.map_or(s.size, |r| r.size);
                let len = s.data.len().max(old.map_or(0, |r| r.written.len()));
                Ok(Reservation { size, offset: s.offset, written: bytes(s.offset, len)? })
            };
            Some([
                reserve(0, symbols)?,
                reserve(1, crate::required(elf, b".dynstr")?)?,
                reserve(2, crate::required(elf, b".gnu.hash")?)?,
                reserve(3, crate::required(elf, b".gnu.version")?)?,
            ])
        } else if self.allocated.is_some() {
            return Err("restored retired dynamic tables".into());
        } else {
            None
        };
        let table = crate::required(elf, b".symtab")?;
        let symbols = Some(Symbols {
            base: self.symbol_base(&table)?,
            offset: table.offset,
            size: table.size,
            file_end: image.len() as u64,
        });
        Ok(Self { symbols, header, data: bytes(self.start, self.data.len())?, tls: None, allocated, ..*self })
    }

    pub(super) fn symbol_base(&self, table: &Section<'_>) -> Result<u64, Error> {
        let Some(old) = &self.symbols else { return Ok(table.offset) };
        if table.offset != old.offset
            && (old.file_end.checked_next_multiple_of(8) != Some(table.offset) || table.size <= old.size)
        {
            return Err("misplaced appended symbol table".into());
        }
        Ok(old.base)
    }

    /// New GLOB_DAT writes can occupy a contiguous prefix of the old
    /// reserve. Dispatch independently checks each site, symbol and use.
    pub fn got_spare(&self, elf: &Elf<'_>) -> Result<Option<u64>, Error> {
        let Some(rela) = unique(elf, b".rela.dyn")? else { return Ok(None) };
        if rela.size <= self.rela_size || unique(elf, b".data.rel.ro")?.is_some() {
            return Ok(None);
        }
        let rows = rela.data.get(self.rela_size as usize..).ok_or("short added relocation table")?;
        if rows.is_empty()
            || !rows.len().is_multiple_of(24)
            || rows.as_chunks::<24>().0.iter().any(|r| r[8..12] != 6u32.to_le_bytes())
        {
            return Ok(None);
        }
        let got = crate::required(elf, b".got")?;
        if self.got != Some((got.addr, got.size)) {
            return Err("changed GOT reservation".into());
        }
        let start = end(got.addr, got.size)?.checked_sub(16384).ok_or("short GOT reserve")?;
        for (i, r) in rows.as_chunks::<24>().0.iter().enumerate() {
            if r[..8] != end(start, i as u64 * 8)?.to_le_bytes() {
                return Err("unexpected new GOT site".into());
            }
        }
        let used = (rows.len() as u64 / 24 * 8).next_multiple_of(16);
        Ok(Some(16384u64.checked_sub(used).ok_or("GOT reserve exceeded")?))
    }

    /// Only the number of search rows may change. Their contents and
    /// ordering are checked against all current FDEs separately.
    pub fn header_padding(&self, s: &Section<'_>, image: &[u8]) -> Result<(u64, u64), Error> {
        let old = self.header.as_ref().ok_or("missing initial frame header")?;
        let (address, offset, size) = (old.address, old.offset, old.rows.len() as u64);
        if (s.addr, s.offset) != (address, offset) || !s.size.abs_diff(size).is_multiple_of(8) {
            return Err("invalid replacement frame header".into());
        }
        let remaining =
            end(end(size, size)?, 0x10000)?.checked_sub(s.size).ok_or("frame header exceeds initial space")?;
        let retired = size.saturating_sub(s.size);
        if retired != 0
            && image.get(end(offset, s.size)? as usize..end(offset, size)? as usize)
                != Some(&old.rows[s.size as usize..])
        {
            return Err("retired frame search rows changed".into());
        }
        Ok((remaining, retired))
    }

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

    pub fn remaining(&self, rela: &Section<'_>, shared: bool) -> Result<u64, Error> {
        let capacity = end(end(self.rela_size, self.rela_size)?, 0x10000)?;
        // Export changes can move the symbol tables without adding
        // any dynamic relocations. The original reservation still applies.
        if rela.addr != self.rela || rela.size < self.rela_size || !shared && rela.size == self.rela_size {
            return Err("unexpected dynamic relocation table extent".into());
        }
        capacity.checked_sub(rela.size).ok_or("dynamic relocation table exceeds initial space".into())
    }
}

/// Each active table has a 16-aligned reservation growing down from the
/// end of the read-only load. Check both file and virtual addresses, then
/// require zeros in every unused interval, including above the last table.
pub(super) fn extensions(
    initial: &Initial,
    p: &Segment,
    spare: &Section<'_>,
    image: &[u8],
    extra: &[&Section<'_>],
) -> Result<(), Error> {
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
    for (i, (s, (name, kind, align))) in extra.iter().rev().zip(expected).enumerate() {
        let prior = initial.allocated.as_ref().map(|tables| &tables[i]);
        let size = prior.map_or(s.size, |r| r.size);
        let cap = end(end(size, size)?, 0x10000)?;
        let offset = tail.checked_sub(cap).ok_or("moved loader table overflow")? & !15;
        if s.size == 0
            || s.size > cap
            || (s.name, s.kind, s.flags, s.align) != (name, kind, 2, align)
            || (s.offset, s.addr) != (end(p.offset, offset)?, end(p.vaddr, offset)?)
        {
            return Err("invalid moved loader table".into());
        }
        let mut unused = end(s.offset, s.size)?;
        if let Some(old) = prior {
            if s.offset != old.offset {
                return Err("moved existing loader reservation".into());
            }
            if let Some(rows) = old.written.get(s.size as usize..) {
                let limit = end(unused, rows.len() as u64)?;
                if image.get(unused as usize..limit as usize) != Some(rows) {
                    return Err("retired loader rows changed".into());
                }
                unused = limit;
            }
        }
        zero(unused, end(p.offset, tail)?)?;
        tail = offset;
    }
    zero(end(spare.offset, spare.size)?, end(p.offset, tail)?)
}

#[cfg(test)]
mod tests {
    use super::{Elf, Header, Initial, Section, retain};

    #[test]
    fn version_definitions_must_fill_the_gap_before_requirements() {
        // Only the section extents used by retain matter here. The dynamic table validator
        // checks the contents and the links between the version tables.
        let section = |name: &'static [u8], offset, size, align| Section {
            name,
            addr: offset,
            offset,
            size,
            align,
            kind: 1,
            flags: 2,
            entsize: 0,
            link: 0,
            info: 0,
            data: &[],
        };
        let retained = |defs, needs| {
            let elf = Elf {
                kind: 3,
                entry: 0,
                phoff: 0,
                segments: vec![],
                symbols: vec![],
                relas: vec![],
                sections: vec![
                    section(b".gnu.hash", 0, 8, 8),
                    section(b".dynsym", 8, 24, 8),
                    section(b".dynstr", 32, 8, 1),
                    section(b".gnu.version", 40, 4, 2),
                    defs,
                    section(b".gnu.version_r", needs, 16, 8),
                    section(b".rela.dyn", 128, 24, 8),
                    section(b".text", 160, 8, 16),
                ],
            };
            retain(&elf, &[0; 168]).unwrap().is_some()
        };
        let defs = section(b".gnu.version_d", 48, 28, 8);
        assert!(retained(defs, 80));
        assert!(retained(section(b".gnu.version_d", 44, 28, 4), 72));
        // Older images place the requirements first.
        assert!(retained(section(b".gnu.version_d", 64, 28, 8), 48));
        assert!(!retained(Section { offset: 49, ..defs }, 80));
        assert!(!retained(Section { align: 0, ..defs }, 80));
        assert!(!retained(section(b".gnu.version_d", 56, 28, 8), 88));
        assert!(!retained(defs, 88));
    }

    #[test]
    fn exact_table_limits_and_retired_search_rows() {
        let rows = [7; 28]; // fixed header and two rows
        let initial = Initial {
            tls: None,
            header: Some(Header { address: 0x2000, offset: 4, rows: rows.into() }),
            start: 0,
            data: Box::new([]),
            rela: 0,
            rela_size: 24,
            capacities: [0; 3],
            symbols: None,
            got: None,
            allocated: None,
        };
        let mut image = [0; 36];
        image[24..32].copy_from_slice(&rows[20..]);
        let s = Section {
            name: b".eh_frame_hdr",
            addr: 0x2000,
            offset: 4,
            size: 20,
            align: 4,
            flags: 2,
            kind: 1,
            entsize: 0,
            data: &[],
            info: 0,
            link: 0,
        };
        assert_eq!(initial.header_padding(&s, &image).unwrap(), (0x10024, 8));
        assert_eq!(initial.header_padding(&Section { size: 36, ..s }, &image).unwrap(), (0x10014, 0));
        // Both reservations end partway through a row. Accept the last
        // whole entry and refuse another one, even with the right stride.
        assert_eq!(initial.header_padding(&Section { size: 0x10034, ..s }, &image).unwrap(), (4, 0));
        let rela = Section { name: b".rela.dyn", addr: 0, size: 2732 * 24, ..s };
        assert_eq!(initial.remaining(&rela, true).unwrap(), 16);
        assert!(initial.remaining(&Section { size: rela.size + 24, ..rela }, true).is_err());
        for bad in [
            Section { size: 24, ..s },
            Section { size: 0x1003c, ..s },
            Section { addr: 0x2004, ..s },
            Section { offset: 0, ..s },
        ] {
            assert!(initial.header_padding(&bad, &image).is_err());
        }
        assert!(initial.header_padding(&s, &image[..31]).is_err());
        image[31] ^= 1;
        assert!(initial.header_padding(&s, &image).is_err());
    }
}
