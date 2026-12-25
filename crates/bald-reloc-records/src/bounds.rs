//! Whether the rows of a table stay inside the section that they relocate.
use crate::Relocations;
use anyhow::Result;
use bald_elf_abi::Rela;
use bald_error::implementation::message as msg;

/// The maxima and the original table used for an exact error on failure.
pub struct Walked<'a>(&'a Relocations<'a>, (u32, u64));

#[inline(always)]
fn widen(symbol: u32, offset: u64, row: Rela) -> (u32, u64) {
    (row.sym().max(symbol), offset.max(row.r_offset))
}

/// The largest symbol index and offset.
#[inline]
fn maxima(table: &Relocations<'_>, mut visit: impl FnMut(Rela)) -> (u32, u64) {
    let (mut symbol, mut offset) = (0, 0);
    match *table {
        Relocations::Full(rows) => {
            for &row in rows {
                visit(row);
                (symbol, offset) = widen(symbol, offset, row);
            }
        }
        Relocations::Compact(rows) => {
            for row in rows {
                let row = row.decode();
                visit(row);
                (symbol, offset) = widen(symbol, offset, row);
            }
        }
    }
    (symbol, offset)
}

impl<'a> Walked<'a> {
    #[inline]
    pub fn scan(table: &'a Relocations<'a>, visit: impl FnMut(Rela)) -> Self {
        Self(table, maxima(table, visit))
    }

    /// A table that the caller has walked, with the largest symbol index and
    /// offset that it met.
    #[inline]
    pub fn scanned(table: &'a Relocations<'a>, maxima: (u32, u64)) -> Self {
        Self(table, maxima)
    }

    pub fn check_deferred(self, name: &str, nsyms: usize, size: u64) -> Result<()> {
        self.check(name, u32::try_from(nsyms).unwrap_or(u32::MAX), false, size)
    }

    /// Prove the table of an allocated target of `size` bytes in range.
    pub fn check(self, name: &str, nsyms: u32, symbols_checked: bool, size: u64) -> Result<()> {
        check_allocated(name, nsyms, *self.0, symbols_checked, size, self.1)
    }
}

/// Prove an allocated target's offsets (and, unless already checked, its
/// symbol indices) in range, so the scans and appliers can index unchecked.
/// Only a failure searches for the culprit.
pub fn check_allocated(
    name: &str,
    nsyms: u32,
    table: Relocations<'_>,
    symbols_checked: bool,
    size: u64,
    (max_symbol, max_offset): (u32, u64),
) -> Result<()> {
    if ((!symbols_checked && max_symbol >= nsyms) || max_offset > size)
        && let Some(bad) = table.iter().find(|r| (!symbols_checked && r.sym() >= nsyms) || r.r_offset > size)
    {
        let offset = bad.r_offset;
        if offset > size {
            return Err(msg(format!("{name}: relocation offset {offset:#x} is outside its {size}-byte section")));
        }
        return Err(msg(format!("{name}: relocation references symbol {} but the table has {}", bad.sym(), nsyms)));
    }
    Ok(())
}
