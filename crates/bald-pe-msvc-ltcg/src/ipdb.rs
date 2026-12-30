//! Record strides for the module, function and data tables in generated.ipdb.
//! Strides changed twice under 0x41f. Field offsets used by groups stayed fixed.
use anyhow::{Context, Result, ensure};
use bald_codeview_types::u32_at;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64 as X64, IMAGE_FILE_MACHINE_ARM64 as ARM64, IMAGE_FILE_MACHINE_I386 as X86,
};
use std::slice::ChunksExact;

#[derive(Debug)]
pub(super) struct UnknownLayout(String);
impl std::fmt::Display for UnknownLayout {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

pub struct Tables<'a> {
    pub modules: ChunksExact<'a, u8>,
    pub functions: ChunksExact<'a, u8>,
    pub data: ChunksExact<'a, u8>,
}

// Each descriptor contains a self-relative offset and a record count.
// Check the next descriptor too. A wrong stride can stay in bounds while
// silently mapping a function to another module's debug information.
fn table(db: &[u8], at: usize, stride: usize) -> Result<ChunksExact<'_, u8>> {
    let start = at.checked_add(u32_at(db, at)? as usize).context("invalid IPDB table offset")?;
    let len = (u32_at(db, at + 4)? as usize).checked_mul(stride).context("invalid IPDB table size")?;
    let next = (at + 8).checked_add(u32_at(db, at + 8)? as usize).context("invalid IPDB table end")?;
    let body = db.get(start..next).context("truncated IPDB table")?;
    ensure!(len.checked_next_multiple_of(16) == Some(body.len()), "unexpected IPDB record layout");
    Ok(body[..len].chunks_exact(stride))
}

pub fn tables(db: &[u8], machine: u16) -> Result<Tables<'_>> {
    ensure!(u32_at(db, 0)? == 0x7f512e48, "invalid LTCG IPDB signature");
    let format = u32_at(db, 4)?;
    let major = u32_at(db, 12)?;
    let minor = u32_at(db, 16)?;
    let (at, module, function, data) = match (machine, format, major, minor) {
        // VS 2017 LINK packs the version into two DWORDs instead of four.
        (X64, 0x41b, 19, 0x69ae0000) => (0x2c, 40, 208, 44),
        (X64 | X86, 0x41f, 19, 29..=44) => (0x30, 56, 280, 44),
        (ARM64 | 0xa641, 0x41f, 19, 29..=40) => (0x30, 56, 280, 48),
        (ARM64, 0x41f, 19, 41..=44 | 50) | (0xa641, 0x41f, 19, 41..=44) => (0x30, 60, 280, 48),
        (X64 | X86, 0x41f, 19, 50) => (0x30, 60, 280, 44),
        (X86, 0x41f, 19, 51) => (0x30, 56, 296, 48),
        (X64, 0x41f, 19, 51) => (0x30, 60, 296, 48),
        (ARM64, 0x41f, 19, 51) => (0x30, 64, 296, 48),
        (X86, 0x420, 19, 53) => (0x30, 56, 328, 48),
        (X64, 0x420, 19, 52 | 53) | (X86, 0x420, 19, 52) => (0x30, 60, 328, 48),
        (ARM64, 0x420, 19, 52 | 53) | (0xa641, 0x420, 19, 52) => (0x30, 64, 328, 48),
        // A newer compiler with the same header can prove the record
        // widths independently. Never guess when alignment hides a stride.
        _ => {
            let inferred = match (machine, format, major, minor) {
                (X86 | X64, 0x420, 19, 54..) => {
                    widths(db).filter(|&(m, f, d)| f == 328 && d == 48 && (m == 60 || (machine == X86 && m == 56)))
                }
                (ARM64 | 0xa641, 0x420, 19, 53..) => widths(db).filter(|&w| w == (64, 328, 48)),
                _ => None,
            };
            let Some((m, f, d)) = inferred else {
                let msg = format!(
                    "unsupported LTCG IPDB format {format:#x} from MSVC {major}.{minor} for machine {machine:#x}"
                );
                return Err(anyhow::Error::msg(UnknownLayout(msg)));
            };
            (0x30, m, f, d)
        }
    };
    Ok(Tables {
        modules: table(db, at, module)?,
        functions: table(db, at + 8, function)?,
        data: table(db, at + 16, data)?,
    })
}

// A span S padded to 16 bytes represents [S-15, S] bytes. Divide
// both ends by the record count and require exactly one possible size.
fn widths(db: &[u8]) -> Option<(usize, usize, usize)> {
    fn width(db: &[u8], at: usize) -> Option<usize> {
        let start = |i: usize| i.checked_add(u32_at(db, i).ok()? as usize);
        let count = u32_at(db, at + 4).ok()? as usize;
        let lo = start(at)?;
        let hi = start(at + 8)?;
        if lo < 176 || hi > db.len() || !lo.is_multiple_of(16) || !hi.is_multiple_of(16) || count == 0 {
            return None;
        }
        let span = hi.checked_sub(lo)?;
        let size = span / count;
        (size > 0 && span.checked_sub(15)?.div_ceil(count) == size).then_some(size)
    }
    Some((width(db, 0x30)?, width(db, 0x38)?, width(db, 0x40)?))
}
