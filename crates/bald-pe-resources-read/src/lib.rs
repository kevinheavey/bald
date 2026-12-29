//! Read the `.rsrc` directory of a precompiled resource object (windres's
//! one `.rsrc`, cvtres's `.rsrc$01` tree and `.rsrc$02` data) back into
//! resources, so several objects merge into one directory as lld and GNU
//! ld merge them, and read the resources of an ordinary `.res` file.
mod tree;

use anyhow::{Context, Result};
use bald_binary_read::lookup::ForwardLookup;
use bald_binary_read::{read_u16_le as u16_at, read_u32_le as u32_at};
use bald_coff::CoffObject;

use bald_pe_resource_values::names::Name;

/// Whether an object holds resources of its own (a `cvtres` object).
pub fn has_resources(object: &CoffObject<'_>) -> bool {
    root(object).is_some()
}

/// The section holding the root directory: `.rsrc` or `.rsrc$01`.
fn root(object: &CoffObject<'_>) -> Option<usize> {
    if !object.has_sections(bald_coff_index::SectionFamilies::RSRC) {
        return None;
    }
    (0..object.sections.len())
        .filter(|&index| {
            let name = object.section_name_at(index);
            name == b".rsrc" || name.starts_with(b".rsrc$")
        })
        .min_by_key(|&index| object.section_name_at(index))
}

/// The resources of `object`; its `.rsrc` sections are left out of the
/// image, since the merged tree replaces them.
pub fn take<'a>(object: &mut CoffObject<'a>) -> Result<Vec<Resource<'a>>> {
    let Some(section) = root(object) else {
        return Ok(Vec::new());
    };
    let resources =
        read(object, section).with_context(|| format!("{}: malformed .rsrc resource directory", object.name))?;
    for index in 0..object.sections.len() {
        let name = object.section_name_at(index);
        if name == b".rsrc" || name.starts_with(b".rsrc$") {
            object.discard_section(index);
        }
    }
    Ok(resources)
}

fn read<'a>(object: &CoffObject<'a>, section: usize) -> Result<Vec<Resource<'a>>> {
    let tree = object.section_data(&object.sections[section]);
    let rows = tree::rows(tree).map_err(anyhow::Error::msg)?;
    let mut resources = Vec::with_capacity(rows.len());
    let mut relocations = ForwardLookup::new(|| object.relocs(section), |r| r.virtual_address as usize);
    for row in rows {
        let relocation = relocations.find(row.leaf).context("a data entry has no relocation")?;
        let symbol =
            object.symbols.get(relocation.symbol.index()).context("relocation symbol is outside the symbol table")?;
        let target = usize::try_from(symbol.section_number)
            .ok()
            .and_then(|number| object.sections.get(number.checked_sub(1)?))
            .context("resource data is not in a section")?;
        let start = symbol.value as usize + row.addend as usize;
        let data = object
            .section_data(target)
            .get(start..start.saturating_add(row.size as usize))
            .context("resource data is outside its section")?;
        resources.push(Resource { typ: row.typ, name: row.name, language: row.language, data, codepage: row.codepage });
    }
    Ok(resources)
}

/// One resource: its type, name and language path, payload and code page.
pub struct Resource<'a> {
    pub typ: Name,
    pub name: Name,
    pub language: u32,
    pub data: &'a [u8],
    pub codepage: u32,
}

fn name(bytes: &[u8], at: &mut usize) -> Option<Name> {
    let first = u16_at(bytes, *at)?;
    *at = at.checked_add(2)?;
    if first == 0xffff {
        let id = u16_at(bytes, *at)?;
        *at = at.checked_add(2)?;
        return Some(Name::Id(u32::from(id)));
    }
    let mut chars = Vec::new();
    let mut ch = first;
    while ch != 0 {
        if chars.len() == u16::MAX as usize {
            return None;
        }
        chars.push(ch);
        ch = u16_at(bytes, *at)?;
        *at = at.checked_add(2)?;
    }
    Some(Name::String(chars))
}

/// `size` rounded up to the 4-byte alignment of `.res` headers and entries.
pub fn align4(size: usize) -> Option<usize> {
    Some(size.checked_add(3)? & !3)
}

/// The resources of a `.res` file, or `None` unless it is one this
/// converter handles. Resource version and characteristics are discarded,
/// like lld-link's resource directory writer.
pub fn res_resources(bytes: &[u8]) -> Option<Vec<Resource<'_>>> {
    // The null resource header's magic distinguishes .res from COFF; LLVM
    // skips the rest of that entry whatever it holds.
    if bytes.get(..16)? != [0, 0, 0, 0, 32, 0, 0, 0, 255, 255, 0, 0, 255, 255, 0, 0] || bytes.len() < 32 {
        return None;
    }
    let mut resources = Vec::new();
    let mut at = 32;
    while at < bytes.len() {
        let size = u32_at(bytes, at)? as usize;
        let header_size = u32_at(bytes, at.checked_add(4)?)? as usize;
        let start = at.checked_add(header_size)?;
        let header = bytes.get(at..start)?;
        let mut pos = 8;
        let typ = name(header, &mut pos)?;
        let name = name(header, &mut pos)?;
        pos = align4(pos)?;
        if pos.checked_add(16)? != header.len() {
            return None;
        }
        let language = u32::from(u16_at(header, pos + 6)?);
        let end = start.checked_add(size)?;
        let data = bytes.get(start..end)?;
        resources.push(Resource { typ, name, language, data, codepage: 0 });
        at = align4(end)?;
        if at > bytes.len() && end != bytes.len() {
            return None;
        }
    }
    Some(resources)
}
