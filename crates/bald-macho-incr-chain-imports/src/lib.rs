//! Stable import-record indices while a chained-fixup patch adds bindings.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_binary_read::{read_u32_le, read_u64_le};
use bald_macho_chain_encoding::imports::{ImportFormat, ImportRow, read_import, set_weak};
use bald_macho_chain_encoding::table::replace_imports;
use rustc_hash::{FxHashMap, FxHashSet};

fn parse(raw: u32) -> Result<ImportFormat, &'static str> {
    ImportFormat::parse(raw).ok_or("unsupported chained-import format")
}
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Identity<'a> {
    name: &'a [u8],
    ordinal: i64,
    weak: bool,
    addend: i64,
}
pub struct Request<'a> {
    pub name: &'a [u8],
    pub ordinal: i64,
    pub weak: bool,
    pub record_addend: i64,
}

/// Update every record for a changed name, preserving indices and addends.
pub fn set_strengths(blob: &mut [u8], strengths: &FxHashMap<String, bool>) -> Result<(), String> {
    if strengths.is_empty() {
        return Ok(());
    }
    let read = |at| read_u32_le(blob, at).ok_or("bad chained imports");
    let imports = read(8)? as usize;
    let symbols = read(12)? as usize;
    let count = read(16)? as usize;
    let format = parse(read(20)?)?;
    let width = format.width();
    let end = count.checked_mul(width).and_then(|n| imports.checked_add(n)).ok_or("chained import size overflows")?;
    if imports < 28 || end > symbols || symbols > blob.len() {
        return Err("chained-import ranges overlap".into());
    }
    for index in 0..count {
        let at = imports + index * width;
        let name_offset = read_record(blob, at, format)?.name_offset as usize;
        let start = symbols.checked_add(name_offset).ok_or("chained import name overflows")?;
        let rest = blob.get(start..).ok_or("bad chained import name")?;
        let end = rest.iter().position(|&b| b == 0).ok_or("unterminated chained import name")?;
        let name = std::str::from_utf8(&rest[..end]).map_err(|_| "invalid chained import name")?;
        if let Some(&weak) = strengths.get(name) {
            let field = read_u32_le(blob, at).ok_or("bad chained imports")?;
            Le::put_at::<u32>(blob, at, set_weak(format, field, weak));
        }
    }
    Ok(())
}

/// Make every record of `names`, which no pointer names any more, a copy of
/// another import's. dyld looks up every record, used or not, and the image
/// is to run where those names are missing; the other records keep their
/// indices, which the image's pointers hold.
pub fn forget(blob: &mut [u8], names: &FxHashSet<String>) -> Result<(), String> {
    if names.is_empty() {
        return Ok(());
    }
    let read = |at| read_u32_le(blob, at).ok_or("bad chained imports");
    let (imports, symbols, count) = (read(8)? as usize, read(12)? as usize, read(16)? as usize);
    let format = parse(read(20)?)?;
    let width = format.width();
    let end = count.checked_mul(width).and_then(|n| imports.checked_add(n)).ok_or("chained import size overflows")?;
    if imports < 28 || end > symbols || symbols > blob.len() {
        return Err("chained-import ranges overlap".into());
    }
    let (mut gone, mut other) = (Vec::new(), None);
    for at in (imports..end).step_by(width) {
        let start = symbols + read_record(blob, at, format)?.name_offset as usize;
        let rest = blob.get(start..).ok_or("bad chained import name")?;
        let len = rest.iter().position(|&b| b == 0).ok_or("unterminated chained import name")?;
        if std::str::from_utf8(&rest[..len]).is_ok_and(|name| names.contains(name)) {
            gone.push(at);
        } else {
            other.get_or_insert(at);
        }
    }
    if !gone.is_empty() {
        let other = other.ok_or("no other import is left")?;
        for at in gone {
            blob.copy_within(other..other + width, at);
        }
    }
    Ok(())
}

/// Existing pointer ordinals remain valid when the import table grows or
/// changes encoding. Different out-of-line addends and binding strengths
/// have distinct records even when their symbol spelling is identical.
pub fn extend(blob: &mut Vec<u8>, requests: &[Request<'_>]) -> Result<Vec<u32>, String> {
    let read = |at| read_u32_le(blob, at).ok_or_else(|| "bad chained imports".to_string());
    if read(0)? != 0 || read(24)? != 0 {
        return Err("unsupported chained-fixup header".into());
    }
    let imports = read(8)? as usize;
    let symbols = read(12)? as usize;
    let count = read(16)? as usize;
    let old_format = parse(read(20)?)?;
    let width = old_format.width();
    let end = count.checked_mul(width).and_then(|n| imports.checked_add(n)).ok_or("chained import size overflows")?;
    if imports < 28 || end > symbols || symbols > blob.len() {
        return Err("chained-import ranges overlap".into());
    }
    if requests.is_empty() {
        return Ok(Vec::new());
    }
    let capacity = count.checked_add(requests.len()).ok_or("chained import capacity overflows")?;
    let mut rows = Vec::with_capacity(capacity);
    let mut index = FxHashMap::default();
    let mut names = FxHashMap::default();
    for i in 0..count {
        let at = imports + i * width;
        let row = read_record(blob, at, old_format)?;
        let at = symbols.checked_add(row.name_offset as usize).ok_or("chained import name overflows")?;
        let rest = blob.get(at..).ok_or("bad chained import name")?;
        let end = rest.iter().position(|&v| v == 0).ok_or("unterminated chained import name")?;
        let name = &rest[..end];
        names.entry(name).or_insert(row.name_offset);
        let identity = Identity { name, ordinal: row.ordinal, weak: row.weak, addend: row.addend };
        index.entry(identity).or_insert(i as u32);
        rows.push(row);
    }
    let mut appended = Vec::new();
    let mut result = Vec::with_capacity(requests.len());
    for request in requests {
        if !(-15..=65520).contains(&request.ordinal) {
            return Err("chained-import ordinal exceeds 16 bits".into());
        }
        let identity = Identity {
            name: request.name,
            ordinal: request.ordinal,
            weak: request.weak,
            addend: request.record_addend,
        };
        let record = if let Some(&record) = index.get(&identity) {
            record
        } else {
            let name_offset = if let Some(&offset) = names.get(request.name) {
                offset
            } else {
                let offset = u32::try_from(
                    (blob.len() - symbols).checked_add(appended.len()).ok_or("chained import names overflow")?,
                )
                .map_err(|_| "chained import names exceed 4 GiB")?;
                appended.extend_from_slice(request.name);
                appended.push(0);
                names.insert(request.name, offset);
                offset
            };
            let record = u32::try_from(rows.len()).map_err(|_| "too many chained imports")?;
            index.insert(identity, record);
            rows.push(ImportRow {
                ordinal: request.ordinal,
                weak: request.weak,
                name_offset,
                addend: request.record_addend,
            });
            record
        };
        result.push(record);
    }
    if rows.len() == count {
        return Ok(result);
    }
    let format = old_format.widen(&rows);
    *blob = replace_imports(blob, imports, symbols, format, &rows, &appended).ok_or("chained imports exceed 4 GiB")?;
    Ok(result)
}

#[cfg(test)]
mod tests;

#[inline(always)]
fn read_record(blob: &[u8], at: usize, format: ImportFormat) -> Result<ImportRow, &'static str> {
    let bad = "bad chained imports";
    let (field, addend) = match format {
        ImportFormat::Plain => (u64::from(read_u32_le(blob, at).ok_or(bad)?), 0),
        ImportFormat::Addend => {
            (u64::from(read_u32_le(blob, at).ok_or(bad)?), u64::from(read_u32_le(blob, at + 4).ok_or(bad)?))
        }
        ImportFormat::Wide => (read_u64_le(blob, at).ok_or(bad)?, read_u64_le(blob, at + 8).ok_or(bad)?),
    };
    Ok(read_import(format, field, addend))
}
