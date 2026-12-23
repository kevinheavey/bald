//! ELF string tables: the bounding NUL bytes a table must have, and the
//! NUL-terminated name at an offset.

use anyhow::Result;
use bald_binary_read::nul_strings::{EMPTY_NAMES, nul_bounded};
use bald_error::implementation::message as msg;

/// The name at `off`, up to its NUL byte or the end of the table. `None`
/// when `off` is out of range or at the end of the table.
#[inline]
pub fn c_str(strtab: &[u8], off: u64) -> Option<&[u8]> {
    let off = usize::try_from(off).ok()?;
    let rest = strtab.get(off..)?;
    if rest.is_empty() {
        return None;
    }
    Some(bald_input_name::c_str(rest, 0))
}

/// Validate a nonempty ELF string table's bounding NUL bytes. ELF also permits
/// an empty table, where only the no-name index zero is valid.
#[inline]
pub fn validate_elf_string_table<'a>(name: &str, table: &'a [u8], what: &str) -> Result<&'a [u8]> {
    if nul_bounded(table) {
        return Ok(table);
    }
    if table.is_empty() {
        return Ok(EMPTY_NAMES);
    }
    Err(msg(format!("{name}: {what} must begin and end with a NUL byte")))
}
