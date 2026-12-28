//! DWARF sections shared by direct Rust and nested C++ name discovery.
use crate::{DebugSections, Unit, shared_abbrevs};
use anyhow::Result;
use bald_binary_read::endian::Endian;
use gimli::{EndianSlice, RunTimeEndian};

pub type Read<'a> = EndianSlice<'a, RunTimeEndian>;

/// The string sections DIE names can live in, and the line table a unit's
/// header is read with.
#[derive(Default)]
pub struct Strings<'a> {
    pub strings: &'a [u8],
    pub offsets: &'a [u8],
    pub line_strings: &'a [u8],
    pub lines: &'a [u8],
}

impl<'a> Strings<'a> {
    /// Borrow the image and pre-parse tables shared by the selected units.
    /// Leave a bad table uncached so each walk can apply its own error policy.
    #[expect(clippy::wildcard_enum_match_arm)]
    pub fn load<'u>(
        &self,
        sections: &DebugSections<'a>,
        units: impl IntoIterator<Item = &'u Unit>,
    ) -> Result<gimli::Dwarf<Read<'a>>> {
        let endian = match sections.endian {
            Endian::Little => RunTimeEndian::Little,
            Endian::Big => RunTimeEndian::Big,
        };
        let mut dwarf = gimli::Dwarf::load(|id| -> Result<Read<'_>> {
            let bytes = match id {
                gimli::SectionId::DebugInfo => sections.info,
                gimli::SectionId::DebugAbbrev => sections.abbrev,
                gimli::SectionId::DebugStr => self.strings,
                gimli::SectionId::DebugStrOffsets => self.offsets,
                gimli::SectionId::DebugLineStr => self.line_strings,
                gimli::SectionId::DebugLine => self.lines,
                gimli::SectionId::DebugAddr => sections.addr,
                _ => &[],
            };
            Ok(EndianSlice::new(bytes, endian))
        })?;
        for offset in shared_abbrevs(units) {
            let offset = gimli::DebugAbbrevOffset(usize::try_from(offset)?);
            if let Ok(table) = dwarf.debug_abbrev.abbreviations(offset) {
                dwarf.abbreviations_cache.set::<Read<'_>>(offset, std::sync::Arc::new(table));
            }
        }
        Ok(dwarf)
    }
}
