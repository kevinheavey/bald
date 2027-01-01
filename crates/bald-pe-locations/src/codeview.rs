//! The line tables of an object's `.debug$S` sections.
use super::{Site, definition};
use bald_coff::CoffObject;
use bald_failure::Failure;
use rustc_hash::FxHashMap;

const SIGNATURE: u32 = 4;
const LINES: u32 = 0xf2;
const STRINGS: u32 = 0xf3;
const CHECKSUMS: u32 = 0xf4;
/// A line number of the compiler's own code, which debuggers step over.
const HIDDEN: [u32; 2] = [0xfe_efee, 0xf0_0f00];

#[derive(Default)]
pub struct Lines<'a> {
    strings: &'a [u8],
    checksums: &'a [u8],
    /// By place.
    rows: Vec<Row>,
}

/// A row's section and offset, and its file's checksum record and line. A
/// contribution's end has no line.
type Row = ((usize, u32), Option<(u32, u32)>);

fn word(data: &[u8], at: usize) -> Option<u32> {
    let bytes = data.get(at..at.checked_add(4)?)?;
    Some(u32::from_le_bytes(bytes.try_into().ok()?))
}

impl<'a> Lines<'a> {
    pub fn read(object: &CoffObject<'a>) -> Self {
        let mut lines = Self::default();
        for (index, section) in object.sections.iter().enumerate() {
            if object.section_name_at(index) == b".debug$S" {
                // Malformed line data still gives the rows before it.
                let _ = lines.section(object, index, object.section_data(section));
            }
        }
        lines.rows.sort_by_key(|&(place, line)| (place, line.is_some()));
        lines
    }

    /// Read one section's subsections up to the first damaged one.
    fn section(&mut self, object: &CoffObject<'a>, index: usize, data: &'a [u8]) -> Result<(), Failure> {
        if word(data, 0).ok_or(Failure::Malformed)? != SIGNATURE {
            return Err(Failure::Malformed);
        }
        // A contribution's header names its code through relocations.
        let mut targets: Option<FxHashMap<u32, usize>> = None;
        let mut at = 4;
        while at < data.len() {
            let kind = word(data, at).ok_or(Failure::Malformed)?;
            let start = at + 8;
            let end =
                start.checked_add(word(data, at + 4).ok_or(Failure::Malformed)? as usize).ok_or(Failure::DoesNotFit)?;
            let body = data.get(start..end).ok_or(Failure::Malformed)?;
            match kind {
                STRINGS => self.strings = body,
                CHECKSUMS => self.checksums = body,
                LINES => {
                    let targets = targets.get_or_insert_with(|| {
                        object.relocs(index).map(|reloc| (reloc.virtual_address, reloc.symbol.index())).collect()
                    });
                    let site = (targets.get(&u32::try_from(start).map_err(|_| Failure::DoesNotFit)?))
                        .and_then(|&symbol| definition(&object.symbols.get(symbol)?));
                    if let Some(site) = site {
                        let _ = self.contribution(site, body);
                    }
                }
                _ => {}
            }
            at = end.next_multiple_of(4);
        }
        Ok(())
    }

    fn contribution(&mut self, code: Site, body: &[u8]) -> Result<(), Failure> {
        let base = code.offset.wrapping_add(word(body, 0).ok_or(Failure::Malformed)?);
        let size = word(body, 8).ok_or(Failure::Malformed)?;
        self.rows.push(((code.section, base.wrapping_add(size)), None));
        let mut at = 12;
        while at < body.len() {
            let file = word(body, at).ok_or(Failure::Malformed)?;
            let count = word(body, at + 4).ok_or(Failure::Malformed)? as usize;
            let block = word(body, at + 8).ok_or(Failure::Malformed)? as usize;
            for row in 0..count {
                let row_at = at
                    .checked_add(12)
                    .ok_or(Failure::DoesNotFit)?
                    .checked_add(row.checked_mul(8).ok_or(Failure::DoesNotFit)?)
                    .ok_or(Failure::DoesNotFit)?;
                let line = word(body, row_at + 4).ok_or(Failure::Malformed)? & 0xff_ffff;
                if !HIDDEN.contains(&line) {
                    let offset = base.wrapping_add(word(body, row_at).ok_or(Failure::Malformed)?);
                    self.rows.push(((code.section, offset), Some((file, line))));
                }
            }
            // A block holds at least its header.
            at = at.checked_add(block.max(12)).ok_or(Failure::DoesNotFit)?;
        }
        Ok(())
    }

    /// The file and line of a place.
    pub fn find(&self, site: Site) -> Option<(&'a [u8], u32)> {
        let after = self.rows.partition_point(|&(place, _)| place <= (site.section, site.offset));
        let ((section, _), line) = self.rows.get(after.checked_sub(1)?)?;
        let (file, line) = (*section == site.section).then_some(*line)??;
        let name = self.strings.get(word(self.checksums, file as usize)? as usize..)?;
        Some((&name[..name.iter().position(|&byte| byte == 0)?], line))
    }
}
