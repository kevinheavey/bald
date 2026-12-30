//! The directories of a resource tree. The proof that they are read as
//! Windows reads them is in `verification/aeneas/ResourceRows.lean`.
#![expect(clippy::needless_range_loop, reason = "the Lean proof reads the loops by index")]

use bald_binary_read::{read_u16_le as u16_at, read_u32_le as u32_at};
use bald_pe_resource_values::names::Name;
use std::collections::HashSet;

/// A language entry with the entry of its data, which is at `leaf`.
pub(crate) struct Row {
    pub(crate) typ: Name,
    pub(crate) name: Name,
    pub(crate) language: u32,
    pub(crate) leaf: usize,
    pub(crate) addend: u32,
    pub(crate) size: u32,
    pub(crate) codepage: u32,
}

/// The `size` bytes that an entry with this `addend` leads to by a symbol
/// that is at `value` in `section`.
pub(crate) fn data(section: &[u8], value: u32, addend: u32, size: u32) -> Option<&[u8]> {
    let start = (value as usize).checked_add(addend as usize)?;
    section.get(start..start.checked_add(size as usize)?)
}

/// The data of each of `rows`. `symbol` has the section number and the value
/// of the symbol that the relocation at a place in the tree is for, and
/// `section` the bytes of the section with an index.
pub(crate) fn datas<'a>(
    rows: &[Row],
    mut symbol: impl FnMut(usize) -> Result<(i32, u32), &'static str>,
    section: impl Fn(usize) -> Option<&'a [u8]>,
) -> Result<Vec<&'a [u8]>, &'static str> {
    let mut datas = Vec::with_capacity(rows.len());
    for index in 0..rows.len() {
        let row = &rows[index];
        let (number, value) = symbol(row.leaf)?;
        if number < 1 {
            return Err("resource data is not in a section");
        }
        let bytes = section(number as usize - 1).ok_or("resource data is not in a section")?;
        datas.push(data(bytes, value, row.addend, row.size).ok_or("resource data is outside its section")?);
    }
    Ok(datas)
}

/// An entry of a directory: its name and its offset field.
struct Entry {
    name: Name,
    offset: u32,
}

fn field(tree: &[u8], at: usize) -> Result<u32, &'static str> {
    u32_at(tree, at).ok_or("truncated directory")
}

/// The string at `at`, after its length.
fn string(tree: &[u8], at: usize) -> Result<Vec<u16>, &'static str> {
    let length = u16_at(tree, at).ok_or("truncated name")?;
    let mut chars = Vec::new();
    for index in 0..usize::from(length) {
        chars.push(u16_at(tree, at + 2 + index * 2).ok_or("truncated name")?);
    }
    Ok(chars)
}

/// The entries of the directory at `at`.
fn directory(tree: &[u8], at: usize) -> Result<Vec<Entry>, &'static str> {
    let named = u16_at(tree, at + 12).ok_or("truncated directory")?;
    let ids = u16_at(tree, at + 14).ok_or("truncated directory")?;
    let mut entries = Vec::new();
    for index in 0..usize::from(named) + usize::from(ids) {
        let entry = at + 16 + index * 8;
        let id = field(tree, entry)?;
        let offset = field(tree, entry + 4)?;
        let name =
            if id & 0x8000_0000 != 0 { Name::String(string(tree, (id & 0x7fff_ffff) as usize)?) } else { Name::Id(id) };
        entries.push(Entry { name, offset });
    }
    Ok(entries)
}

/// Where the directory of an entry is. A tree reaches each directory once;
/// a shared one multiplies the walk.
fn child(seen: &mut HashSet<usize>, offset: u32) -> Result<usize, &'static str> {
    if offset & 0x8000_0000 == 0 {
        return Err("a type or name entry is a leaf");
    }
    let at = (offset & 0x7fff_ffff) as usize;
    if seen.insert(at) { Ok(at) } else { Err("a resource directory is shared") }
}

fn row(tree: &[u8], typ: &Name, name: &Name, entry: &Entry) -> Result<Row, &'static str> {
    if entry.offset & 0x8000_0000 != 0 {
        return Err("a language entry is a directory");
    }
    let Name::Id(language) = &entry.name else {
        return Err("a language entry is named");
    };
    let leaf = entry.offset as usize;
    Ok(Row {
        typ: typ.clone(),
        name: name.clone(),
        language: *language,
        leaf,
        addend: u32_at(tree, leaf).ok_or("truncated data entry")?,
        size: u32_at(tree, leaf + 4).ok_or("truncated data entry")?,
        codepage: u32_at(tree, leaf + 8).ok_or("truncated data entry")?,
    })
}

fn languages(
    tree: &[u8],
    seen: &mut HashSet<usize>,
    rows: &mut Vec<Row>,
    typ: &Name,
    name: &Entry,
) -> Result<(), &'static str> {
    let entries = directory(tree, child(seen, name.offset)?)?;
    for entry in &entries {
        rows.push(row(tree, typ, &name.name, entry)?);
    }
    Ok(())
}

fn names(tree: &[u8], seen: &mut HashSet<usize>, rows: &mut Vec<Row>, typ: &Entry) -> Result<(), &'static str> {
    let entries = directory(tree, child(seen, typ.offset)?)?;
    for name in &entries {
        languages(tree, seen, rows, &typ.name, name)?;
    }
    Ok(())
}

/// All languages of all names of all types, in the order of the tree.
pub(crate) fn rows(tree: &[u8]) -> Result<Vec<Row>, &'static str> {
    let mut rows = Vec::new();
    let mut seen = HashSet::new();
    seen.insert(0);
    let types = directory(tree, 0)?;
    for typ in &types {
        names(tree, &mut seen, &mut rows, typ)?;
    }
    Ok(rows)
}
