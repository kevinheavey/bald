//! The dynamic definitions published by a main executable. This profile
//! accepts exact function names and trusted, frozen DSO lookup surfaces.
use bald_validate_dynsym::{HashStyle, Library};
use bald_validate_elf::{Elf, ReadError, Symbol, dynamic, hash};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

struct Function<'a> {
    file: usize,
    symbol: Symbol<'a>,
    explicit: bool,
    clashes: Vec<usize>,
}

#[derive(Default)]
pub struct Exports<'a>(BTreeMap<&'a [u8], Function<'a>>);

impl<'a> Exports<'a> {
    /// Start with the independently resolved regular definitions. A name
    /// requested by the driver but absent from the link creates no symbol.
    pub fn derive<'b>(
        requested: &[&[u8]],
        definitions: impl Iterator<Item = (usize, Symbol<'a>)>,
        libraries: impl Iterator<Item = &'b Library<'b>>,
    ) -> Result<Self, ReadError> {
        let explicit: BTreeSet<_> = requested.iter().copied().collect();
        let mut providers = BTreeMap::<_, Vec<_>>::new();
        for (i, library) in libraries.enumerate() {
            // A retained DSO's import also causes a matching executable
            // definition to be exported, even for an indirect supplier.
            for import in library.imports() {
                providers.entry(import.name).or_default().push(i);
            }
            for e in library.exports() {
                if e.default {
                    providers.entry(e.symbol.name).or_default().push(i);
                }
            }
        }
        let mut exports = Self::default();
        for (file, symbol) in definitions {
            let name = symbol.name;
            let explicit = explicit.contains(name);
            if symbol.vis == elf::STV_HIDDEN || !explicit && !providers.contains_key(name) {
                continue;
            }
            if !matches!(
                (symbol.kind, symbol.bind, symbol.vis),
                (elf::STT_FUNC, elf::STB_GLOBAL | elf::STB_WEAK, elf::STV_DEFAULT)
            ) || symbol.size == 0
            {
                return Err(ReadError::Unsupported(format!("executable export {:?}", String::from_utf8_lossy(name))));
            }
            exports
                .0
                .insert(name, Function { file, symbol, explicit, clashes: providers.remove(name).unwrap_or_default() });
        }
        Ok(exports)
    }

    pub fn roots(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.0.values().map(|f| (f.file, f.symbol.section))
    }

    pub fn len_rows(&self) -> usize {
        self.0.len()
    }

    pub fn check_scope(&self, needed: &[usize]) -> Result<(), ReadError> {
        // A possibly dropped provider cannot justify an extra GC root.
        if self.0.values().any(|f| !f.explicit && !f.clashes.iter().any(|i| needed.contains(i))) {
            return Err(ReadError::Unsupported("export overlaps only an omitted provider".into()));
        }
        Ok(())
    }

    pub fn consume(
        &mut self,
        image: &Elf<'_>,
        address: &impl Fn(usize, usize) -> Option<u64>,
        name: &[u8],
        record: &[u8; 24],
        version: u16,
    ) -> Result<(), ReadError> {
        let f = self.0.remove(name).ok_or("unexpected executable export")?;
        let symbol = f.symbol;
        let value = address(f.file, symbol.section)
            .and_then(|base| base.checked_add(symbol.value))
            .ok_or("missing executable export section")?;
        let output = usize::from(u16::from_le_bytes(record[6..8].try_into().unwrap()));
        let section = image.sections.get(output).ok_or("bad executable export section")?;
        if version != elf::VER_NDX_GLOBAL
            || record[4] != ((symbol.bind << 4) | symbol.kind)
            || record[5] != symbol.vis
            || section.flags & 6 != 6
            || value < section.addr
            || value.checked_add(symbol.size).is_none_or(|end| end > section.addr.saturating_add(section.size))
            || record[8..16] != value.to_le_bytes()
            || record[16..] != symbol.size.to_le_bytes()
        {
            return Err(format!("wrong executable export {:?}", String::from_utf8_lossy(name)).into());
        }
        Ok(())
    }
}

/// Each row records a verified name and whether the name belongs in
/// the GNU hashed suffix, including canonical PLT addresses and copies.
pub fn hashes(view: &dynamic::Tables<'_>, expected: HashStyle, rows: &[(&[u8], bool)]) -> Result<(), ReadError> {
    if view.sysv.is_some() != (expected != HashStyle::Gnu) || view.gnu.is_some() != (expected != HashStyle::Sysv) {
        return Err("wrong client hash style".into());
    }
    if let Some(table) = view.sysv {
        hash::check_sysv(table.data, rows.len() + 1, |row| rows[row - 1].0)?;
    }
    if let Some(table) = view.gnu {
        if let Some(index) = rows.iter().position(|row| row.1) {
            if rows[index..].iter().any(|row| !row.1) {
                return Err("wrong hashed client rows".into());
            }
            hash::check_gnu(table.data, index + 1..rows.len() + 1, |row| rows[row - 1].0)?;
            return Ok(());
        }
        let data = table.data;
        let word = |i: usize| u32::from_le_bytes(data[i..i + 4].try_into().unwrap());
        // No exported symbols. GNU ld points at row one, Bald at the end.
        if data.len() != 28
            || word(0) != 1
            || !matches!(word(4) as usize,n if n==1||n==rows.len()+1)
            || word(8) != 1
            || word(12) >= 32
            || data[16..] != [0; 12]
        {
            return Err("wrong client GNU hash".into());
        }
    }
    Ok(())
}
