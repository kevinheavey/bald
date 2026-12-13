//! Executable storage for imported data. The provider determines size,
//! alignment and protection. The independent field checker verifies all
//! references to each proposed copy address.
use bald_validate_dynsym::Library;
use bald_validate_elf::{Elf, ReadError, Section, dynamic::Tables, storage::Object};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

fn long(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

fn is_copy(row: &[u8; 24]) -> bool {
    row[8..12] == elf::R_X86_64_COPY.to_le_bytes()
}

/// A placement hint for two section families which can share ordinary
/// input contributions with one or more loader-initialized objects.
pub struct Storage {
    pub name: &'static [u8],
    pub prefix: u64,
    pub total: u64,
}

/// Only propose storage boundaries here. Copies::check independently
/// checks the symbols, actual offsets, input placements and section size.
pub fn sections(image: &Elf<'_>) -> Result<Vec<Storage>, ReadError> {
    let mut result = Vec::new();
    let symbols =
        image.sections.iter().find(|s| s.name == b".dynsym").ok_or("missing client symbols")?.data.as_chunks::<24>().0;
    let Some(table) = image.sections.iter().find(|s| s.name == b".rela.dyn") else { return Ok(result) };
    for name in [b".bss".as_slice(), b".data.rel.ro"] {
        let Some(s) = image.sections.iter().find(|s| s.name == name) else { continue };
        let mut first = None;
        let mut last = 0;
        for r in table.data.as_chunks::<24>().0.iter().filter(|r| is_copy(r)) {
            let Some(at) = long(r).checked_sub(s.addr).filter(|&v| v < s.size) else { continue };
            let idx = u32::from_le_bytes(r[12..16].try_into().unwrap()) as usize;
            let size = long(&symbols.get(idx).ok_or("bad COPY symbol index")?[16..]);
            first = Some(first.map_or(at, |prev: u64| prev.min(at)));
            last = last.max(at.checked_add(size).ok_or("COPY overflow")?);
        }
        if let Some(first) = first {
            result.push(Storage { name, prefix: if first == 0 { last } else { 0 }, total: s.size });
        }
    }
    Ok(result)
}

struct Region {
    address: u64,
    align: u64,
    size: u64,
    ordinary: bool,
}

fn zero(section: &Section<'_>, start: u64, end: u64) -> Result<(), ReadError> {
    if section.kind == elf::SHT_NOBITS {
        return Ok(());
    }
    let at = |va: u64| va.checked_sub(section.addr).ok_or("COPY padding outside storage").map(|v| v as usize);
    if section.data.get(at(start)?..at(end)?).is_none_or(|b| b.iter().any(|&byte| byte != 0)) {
        return Err("wrong COPY contents or padding".into());
    }
    Ok(())
}

fn ordinary(
    objects: &[Elf<'_>],
    address: impl Fn(usize, usize) -> Option<u64>,
    section: &Section<'_>,
) -> Result<Option<Region>, ReadError> {
    let name = section.name;
    let mut ranges = Vec::new();
    let mut align = 1;
    for (file, obj) in objects.iter().enumerate() {
        for (index, input) in obj.sections.iter().enumerate() {
            if input.name != name && !input.name.strip_prefix(name).is_some_and(|s| s.starts_with(b".")) {
                continue;
            }
            if let Some(at) = address(file, index) {
                ranges.push((at, at.checked_add(input.size).ok_or("input address overflow")?));
                align = align.max(input.align);
            }
        }
    }
    // Ordinary placement established each contribution's position and
    // alignment. Account for the gaps between consecutive members too.
    ranges.sort_unstable();
    for pair in ranges.windows(2) {
        zero(section, pair[0].1, pair[1].0)?;
    }
    let Some(&(start, _)) = ranges.first() else { return Ok(None) };
    let end = ranges.last().unwrap().1;
    Ok((end > start).then_some(Region { address: start, size: end - start, align, ordinary: true }))
}

struct Site {
    address: u64,
    section: usize,
    source: Object,
}

#[derive(Default)]
pub struct Copies(BTreeMap<usize, Site>);

impl Copies {
    pub fn contains(&self, row: usize) -> bool {
        self.0.contains_key(&row)
    }

    pub fn register(
        &mut self,
        row: usize,
        record: &[u8; 24],
        library: &Library<'_>,
        provider_row: usize,
    ) -> Result<(), ReadError> {
        let source =
            library.storage(provider_row).ok_or_else(|| ReadError::Unsupported("missing mapped COPY source".into()))?;
        let symbol = library.exports().iter().find(|e| e.row == provider_row).ok_or("missing COPY export")?.symbol;
        let end = symbol.value.checked_add(symbol.size).ok_or("COPY source overflow")?;
        // Splitting aliases would give the same object two identities.
        if library.exports().iter().any(|e| {
            e.row != provider_row
                && e.symbol.section == symbol.section
                && e.symbol.value < end
                && symbol.value < e.symbol.value.saturating_add(e.symbol.size.max(1))
        }) {
            return Err(ReadError::Unsupported("aliased COPY source".into()));
        }
        let address = long(&record[8..]);
        let section = usize::from(u16::from_le_bytes(record[6..8].try_into().unwrap()));
        if record[4] != source.bind << 4 | elf::STT_OBJECT
            || record[5] != 0
            || section == 0
            || address == 0
            || long(&record[16..]) != source.size
            || self.0.insert(row, Site { address, section, source }).is_some()
        {
            return Err(format!("wrong COPY symbol metadata at row {row}").into());
        }
        Ok(())
    }

    /// Check the COPY block immediately before absolute pointer writes.
    /// Return the total number of non-GOT rows at the tail of .rela.dyn.
    pub fn check(
        &self,
        image: &Elf<'_>,
        view: &Tables<'_>,
        trailing: usize,
        lld: bool,
        objects: &[Elf<'_>],
        address: impl Fn(usize, usize) -> Option<u64>,
    ) -> Result<usize, ReadError> {
        let rows = view.section(b".rela.dyn").map_or(&[][..], |s| s.data.as_chunks::<24>().0);
        let end = rows.len().checked_sub(trailing).ok_or("short relocation table")?;
        let start = end.checked_sub(self.0.len()).ok_or("missing COPY relocations")?;
        let mut seen = BTreeSet::new();
        if rows.iter().filter(|r| is_copy(r)).count() != self.0.len() {
            return Err("wrong COPY count".into());
        }
        for r in &rows[start..end] {
            let row = u32::from_le_bytes(r[12..16].try_into().unwrap()) as usize;
            if !is_copy(r)
                || !seen.insert(row)
                || r[16..] != [0; 8]
                || self.0.get(&row).is_none_or(|s| s.address != long(r))
            {
                return Err(format!("wrong COPY relocation for symbol {row}").into());
            }
        }
        let mut claimed: BTreeSet<_> = sections(image)?.into_iter().map(|s| s.name).collect();
        for (relro, name, kind) in
            [(false, b".bss".as_slice(), elf::SHT_NOBITS), (true, b".data.rel.ro", elf::SHT_PROGBITS)]
        {
            let mut regions = Vec::new();
            for site in self.0.values().filter(|s| s.source.relro == relro) {
                let s = image.sections.get(site.section).ok_or("missing COPY section")?;
                if s.name != name {
                    return Err("wrong COPY section".into());
                }
                regions.push(Region {
                    address: site.address,
                    align: site.source.align,
                    size: site.source.size,
                    ordinary: false,
                });
            }
            if regions.is_empty() {
                continue;
            }
            let mut matches = image.sections.iter().filter(|s| s.name == name);
            let s = matches.next().ok_or("missing COPY storage")?;
            if let Some(block) = ordinary(objects, &address, s)? {
                regions.push(block);
            }
            let align = regions.iter().map(|r| r.align).max().unwrap();
            if !claimed.remove(name)
                || matches.next().is_some()
                || (s.kind, s.flags, s.align) != (kind, 3, align)
                || (s.entsize, s.info, s.link) != (0, 0, 0)
                || !s.addr.is_multiple_of(align)
            {
                return Err("wrong COPY section metadata".into());
            }
            // Accept any permutation. Demand exactly the alignment gaps
            // implied by that order, with no overlapping or spare bytes.
            regions.sort_by_key(|r| r.address);
            let mut cursor = s.addr;
            for r in regions {
                if r.align == 0 || cursor.checked_next_multiple_of(r.align) != Some(r.address) {
                    return Err("wrong COPY placement".into());
                }
                let end = r.address.checked_add(r.size).ok_or("COPY overflow")?;
                zero(s, cursor, if r.ordinary { r.address } else { end })?;
                cursor = end;
            }
            if !relro && !lld {
                cursor = cursor.checked_next_multiple_of(8).ok_or("COPY BSS extent overflow")?;
            }
            if cursor - s.addr != s.size {
                return Err("wrong COPY extent".into());
            }
        }
        if !claimed.is_empty() {
            return Err("unexplained COPY section".into());
        }
        Ok(rows.len() - start)
    }
}
