//! Where the compiler of a unit writes addresses of functions.
use bald_dwarf_read::{AttrSpec, DW_AT_ADDR_BASE, Reader};
use bald_elf_replace_elf::Elf;
use bald_elf_types::SHF_COMPRESSED;

const DW_UT_COMPILE: u8 = 1;

/// Which functions' addresses `.debug_info` may hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Addresses {
    /// It has them all in `.debug_addr`, and their indexes.
    Apart,
    /// Of GCC's: only those of the object's own.
    OfItsOwn,
    Anywhere,
}

/// The image's sections that tell of units.
pub struct Tables<'i> {
    abbreviations: &'i [u8],
    strings: &'i [u8],
}

impl<'i> Tables<'i> {
    pub fn of(elf: &Elf<'i>) -> Self {
        let bytes = |name: &[u8]| {
            let section = elf.sections[elf.find(name)?];
            section.bytes(elf.data).filter(|_| section.flags & SHF_COMPRESSED == 0)
        };
        Self {
            abbreviations: bytes(b".debug_abbrev").unwrap_or_default(),
            strings: bytes(b".debug_str").unwrap_or_default(),
        }
    }

    /// What the units of `info`, an object's, may hold: any if they differ,
    /// as those of a partial link may.
    pub fn addresses(&self, info: &[u8]) -> Addresses {
        let mut all = None;
        let mut rest = info;
        while !rest.is_empty() {
            let Some((unit, after)) = split(rest) else { return Addresses::Anywhere };
            let this = self.unit(unit).unwrap_or(Addresses::Anywhere);
            if this == Addresses::Anywhere || all.is_some_and(|all| all != this) {
                return Addresses::Anywhere;
            }
            all = Some(this);
            rest = after;
        }
        all.unwrap_or(Addresses::Anywhere)
    }

    /// What `unit` may hold, past its length, by its first entry.
    fn unit(&self, unit: &[u8]) -> Option<Addresses> {
        let mut reader = Reader::new(unit);
        let table = match reader.u16().ok()? {
            2..=4 => {
                let table = reader.u32().ok()?;
                reader.u8().ok()?;
                table
            }
            5 if reader.u8().ok()? == DW_UT_COMPILE => {
                reader.u8().ok()?;
                reader.u32().ok()?
            }
            _ => return None,
        };
        let code = reader.uleb().ok()?;
        // GCC's starts with the offset of its name, which is found without
        // the entry's abbreviation, one of its last.
        let first = usize::try_from(reader.u32().ok()?).ok()?;
        let named = |at: usize| self.strings.get(at..).is_some_and(|string| string.starts_with(b"\0GNU C"));
        if first.checked_sub(1).is_some_and(named) {
            return Some(Addresses::OfItsOwn);
        }
        self.indexes(table, code)?.then_some(Addresses::Apart)
    }

    /// Whether the entries of `code` in the table at `offset` tell where the
    /// unit's part of `.debug_addr` is.
    fn indexes(&self, offset: u32, code: u64) -> Option<bool> {
        let mut reader = Reader::at(self.abbreviations, offset as usize).ok()?;
        loop {
            let this = reader.uleb().ok()?;
            if this == 0 {
                return None;
            }
            reader.uleb().ok()?;
            reader.u8().ok()?;
            let mut indexes = false;
            loop {
                let (attribute, form) = (reader.uleb().ok()?, reader.uleb().ok()?);
                if (attribute, form) == (0, 0) {
                    break;
                }
                AttrSpec::read(attribute, form, &mut reader).ok()?;
                indexes |= attribute == DW_AT_ADDR_BASE;
            }
            if this == code {
                return Some(indexes);
            }
        }
    }
}

/// The first unit of `units` past its length, and what follows it.
fn split(units: &[u8]) -> Option<(&[u8], &[u8])> {
    let (length, rest) = units.split_first_chunk()?;
    let length = u32::from_le_bytes(*length);
    // (The greatest are other formats'.)
    if length >= 0xffff_fff0 { None } else { rest.split_at_checked(length as usize) }
}

/// A unit's compiler is told by its first entry, whatever is before that in
/// the table; an object of two compilers' may hold what either's may.
#[test]
fn the_compiler_of_each_unit_tells_where_its_addresses_are() {
    let abbreviations = [
        &[0xff][..],
        // Another entry, then Clang's with and without an index.
        &[9, 0x24, 0, 0x03, 0x08, 0, 0],
        &[1, 0x11, 1, 0x25, 0x25, 0x73, 0x17, 0, 0, 2, 0x11, 1, 0x25, 0x0e, 0, 0, 0],
    ]
    .concat();
    let tables = Tables { abbreviations: &abbreviations, strings: b"\0GNU C++17 13.3.0\0clang\0" };
    let four = |entry: &[u8]| [&[7 + entry.len() as u8, 0, 0, 0, 4, 0, 1, 0, 0, 0, 8], entry].concat();
    let five = |entry: &[u8]| [&[8 + entry.len() as u8, 0, 0, 0, 5, 0, 1, 8, 1, 0, 0, 0], entry].concat();
    let gcc = [0xec, 1, 1, 0, 0, 0, 33];
    let indexed = [1, 0, 8, 0, 0, 0];
    let clang = [2, 18, 0, 0, 0];
    assert_eq!(tables.addresses(&four(&gcc)), Addresses::OfItsOwn);
    assert_eq!(tables.addresses(&five(&gcc)), Addresses::OfItsOwn);
    assert_eq!(tables.addresses(&five(&indexed)), Addresses::Apart);
    assert_eq!(tables.addresses(&four(&clang)), Addresses::Anywhere);
    assert_eq!(tables.addresses(&[five(&indexed), five(&gcc)].concat()), Addresses::Anywhere);
    assert_eq!(tables.addresses(&[four(&gcc), five(&gcc)].concat()), Addresses::OfItsOwn);
    assert_eq!(tables.addresses(&four(&gcc)[..10]), Addresses::Anywhere);
}
