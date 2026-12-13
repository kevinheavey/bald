//! Executable storage for imported data. The provider determines size,
//! alignment and protection. The independent field checker verifies all
//! references to each proposed copy address.
use bald_validate_dynsym::Library;
use bald_validate_elf::{Elf, ReadError, dynamic::Tables, storage::Object};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

fn long(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

fn is_copy(row: &[u8; 24]) -> bool {
    row[8..12] == elf::R_X86_64_COPY.to_le_bytes()
}

/// Tentative ownership for ordinary placement. Copies::check must
/// subsequently explain the entire contents of every such section.
pub fn sections<'a>(image: &Elf<'a>) -> BTreeSet<&'a [u8]> {
    let offsets: BTreeSet<_> = image
        .sections
        .iter()
        .filter(|s| s.name == b".rela.dyn")
        .flat_map(|s| s.data.as_chunks::<24>().0)
        .filter(|row| is_copy(row))
        .map(|row| long(row))
        .collect();
    image
        .sections
        .iter()
        .filter(|s| {
            matches!(s.name, b".bss" | b".data.rel.ro")
                && offsets.range(s.addr..).next().is_some_and(|&offset| offset - s.addr < s.size)
        })
        .map(|s| s.name)
        .collect()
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
    pub fn check(&self, image: &Elf<'_>, view: &Tables<'_>, trailing: usize, lld: bool) -> Result<usize, ReadError> {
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
        let mut claimed = sections(image);
        for (relro, name, kind) in
            [(false, b".bss".as_slice(), elf::SHT_NOBITS), (true, b".data.rel.ro", elf::SHT_PROGBITS)]
        {
            let mut sites: Vec<_> = self.0.values().filter(|s| s.source.relro == relro).collect();
            let Some(align) = sites.iter().map(|s| s.source.align).max() else { continue };
            let mut matches = image.sections.iter().enumerate().filter(|(_, s)| s.name == name);
            let (idx, s) = matches.next().ok_or("missing COPY storage")?;
            if !claimed.remove(name)
                || matches.next().is_some()
                || (s.kind, s.flags, s.align) != (kind, 3, align)
                || (s.entsize, s.info, s.link) != (0, 0, 0)
                || !s.addr.is_multiple_of(align)
                || s.data.iter().any(|&b| b != 0)
            {
                return Err("wrong COPY section metadata or contents".into());
            }
            // Accept any permutation. Demand exactly the alignment gaps
            // implied by that order, with no overlapping or spare bytes.
            sites.sort_by_key(|s| s.address);
            let mut cursor = s.addr;
            for site in sites {
                if site.section != idx || cursor.checked_next_multiple_of(site.source.align) != Some(site.address) {
                    return Err("wrong COPY placement".into());
                }
                cursor = site.address.checked_add(site.source.size).ok_or("COPY overflow")?;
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
