//! The bytes of a resource directory: types, their names, the languages of
//! each, the name strings and the data. The proof that Windows reads back
//! what is given is in `verification/aeneas/ResourceFill.lean`.
#![expect(clippy::needless_range_loop, reason = "the Lean proof reads the loops by index")]

use crate::names::Name;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_failure::Failure;

/// One resource. `order` is its place among the data where that isn't the
/// order of the tree.
pub struct Leaf<'a> {
    pub language: u32,
    pub data: &'a [u8],
    pub codepage: u32,
    pub order: usize,
}

/// The languages of one name. `order` places the string of the name.
pub struct Named<'a> {
    pub name: &'a Name,
    pub order: usize,
    pub leaves: Vec<Leaf<'a>>,
}

/// The names of one type.
pub struct Typed<'a> {
    pub name: &'a Name,
    pub order: usize,
    pub names: Vec<Named<'a>>,
}

/// The field at `at` leads to the string of a type, or of name `name - 1`
/// of it.
struct Text {
    at: usize,
    order: usize,
    typ: usize,
    name: usize,
}

/// The field at `at` leads to a leaf, by its place in the tree.
struct Data {
    at: usize,
    order: usize,
    typ: usize,
    name: usize,
    leaf: usize,
}

fn put16(out: &mut [u8], at: usize, value: u16) {
    Le::put_at::<u16>(out, at, value);
}

fn put32(out: &mut [u8], at: usize, value: u32) {
    Le::put_at::<u32>(out, at, value);
}

/// Adds a directory of `count` entries, the first `named` with strings.
fn directory(out: &mut Vec<u8>, count: usize, named: usize) -> Option<usize> {
    let count = u16::try_from(count).ok()?;
    let named = u16::try_from(named).ok()?;
    let at = out.len();
    out.resize(at.checked_add(16 + usize::from(count) * 8)?, 0);
    put16(out, at + 12, named);
    put16(out, at + 14, count - named);
    Some(at)
}

/// Offsets leave the top bit to say what they lead to.
fn offset(at: usize) -> Option<u32> {
    let at = u32::try_from(at).ok()?;
    if at >= 0x8000_0000 { None } else { Some(at) }
}

/// The entry at `at` for a directory at `child`. One with a string gets its
/// name later.
fn entry(out: &mut [u8], at: usize, name: &Name, child: usize) -> Result<(), Failure> {
    let id = match name {
        Name::Id(id) => *id,
        Name::String(_) => 0,
    };
    put32(out, at, id);
    put32(out, at + 4, offset(child).ok_or(Failure::DoesNotFit)? | 0x8000_0000);
    Ok(())
}

fn is_text(name: &Name) -> bool {
    matches!(name, Name::String(_))
}

fn note(texts: &mut Vec<Text>, name: &Name, text: Text) {
    if is_text(name) {
        texts.push(text);
    }
}

/// Adds the directory of a type.
fn type_directory(out: &mut Vec<u8>, names: &[Named<'_>]) -> Option<usize> {
    let mut named = 0;
    for name in names {
        named += usize::from(is_text(name.name));
    }
    directory(out, names.len(), named)
}

/// The directory at `at` waits for the data of its languages.
fn language_level(leaves: &mut Vec<Data>, languages: &[Leaf<'_>], (typ, name): (usize, usize), at: usize) {
    for leaf in 0..languages.len() {
        leaves.push(Data { at: at + 16 + leaf * 8, order: languages[leaf].order, typ, name, leaf });
    }
}

/// Fills the directory at `at` of type number `typ` and adds those of its
/// names. Strings and languages wait with the places of their entries.
fn name_level(
    out: &mut Vec<u8>,
    texts: &mut Vec<Text>,
    leaves: &mut Vec<Data>,
    (typ, names): (usize, &[Named<'_>]),
    at: usize,
) -> Result<(), Failure> {
    for index in 0..names.len() {
        let name = &names[index];
        let at = at + 16 + index * 8;
        let child = directory(out, name.leaves.len(), 0).ok_or(Failure::DoesNotFit)?;
        entry(out, at, name.name, child)?;
        note(texts, name.name, Text { at, order: name.order, typ, name: index + 1 });
        language_level(leaves, &name.leaves, (typ, index), child);
    }
    Ok(())
}

/// Adds an entry for the data of each leaf and leads the leaf there. Then
/// the field that leads to the data is the first word of that entry, an
/// offset until relocated.
fn data_entries(out: &mut Vec<u8>, types: &[Typed<'_>], leaves: &mut [Data], codepages: bool) -> Result<(), Failure> {
    for index in 0..leaves.len() {
        let data = &leaves[index];
        let leaf = &types[data.typ].names[data.name].leaves[data.leaf];
        let place = out.len();
        out.resize(place.checked_add(16).ok_or(Failure::DoesNotFit)?, 0);
        put32(out, data.at, leaf.language);
        put32(out, data.at + 4, offset(place).ok_or(Failure::DoesNotFit)?);
        put32(out, place + 4, u32::try_from(leaf.data.len()).map_err(|_| Failure::DoesNotFit)?);
        // GNU ld keeps each leaf's code page; lld's writer stores zero.
        put32(out, place + 8, if codepages { leaf.codepage } else { 0 });
        leaves[index].at = place;
    }
    Ok(())
}

fn string(out: &mut Vec<u8>, at: usize, name: &Name) -> Result<(), Failure> {
    let Name::String(chars) = name else { return Ok(()) };
    let place = offset(out.len()).ok_or(Failure::DoesNotFit)?;
    put32(out, at, place | 0x8000_0000);
    out.extend_from_slice(&u16::try_from(chars.len()).map_err(|_| Failure::DoesNotFit)?.to_le_bytes());
    for ch in chars {
        out.extend_from_slice(&ch.to_le_bytes());
    }
    Ok(())
}

fn strings(out: &mut Vec<u8>, types: &[Typed<'_>], texts: &[Text]) -> Result<(), Failure> {
    for text in texts {
        let typ = &types[text.typ];
        string(out, text.at, if text.name == 0 { typ.name } else { typ.names[text.name - 1].name })?;
    }
    Ok(())
}

fn pad(out: &mut Vec<u8>, align: usize) -> Result<(), Failure> {
    out.resize(out.len().checked_next_multiple_of(align).ok_or(Failure::DoesNotFit)?, 0);
    Ok(())
}

/// Each resource's data is eight-byte padded.
fn contents(out: &mut Vec<u8>, types: &[Typed<'_>], entries: &[Data]) -> Result<(), Failure> {
    for entry in entries {
        pad(out, 8)?;
        let place = u32::try_from(out.len()).map_err(|_| Failure::DoesNotFit)?;
        put32(out, entry.at, place);
        out.extend_from_slice(types[entry.typ].names[entry.name].leaves[entry.leaf].data);
    }
    pad(out, 8)
}

/// The directories, with `texts` and `leaves` left to fill. GNU ld's tree
/// has the names of a type right after it; lld's has all types first.
fn directories(
    out: &mut Vec<u8>,
    texts: &mut Vec<Text>,
    leaves: &mut Vec<Data>,
    types: &[Typed<'_>],
    gnu: bool,
) -> Result<(), Failure> {
    let mut named = 0;
    for typ in types {
        named += usize::from(is_text(typ.name));
    }
    let root = directory(out, types.len(), named).ok_or(Failure::DoesNotFit)?;
    let mut places = Vec::with_capacity(types.len());
    for index in 0..types.len() {
        let typ = &types[index];
        let at = root + 16 + index * 8;
        let child = type_directory(out, &typ.names).ok_or(Failure::DoesNotFit)?;
        entry(out, at, typ.name, child)?;
        note(texts, typ.name, Text { at, order: typ.order, typ: index, name: 0 });
        places.push(child);
        if gnu {
            name_level(out, texts, leaves, (index, &typ.names), child)?;
        }
    }
    if !gnu {
        for index in 0..types.len() {
            name_level(out, texts, leaves, (index, &types[index].names), places[index])?;
        }
    }
    Ok(())
}

/// The directory, and the places in it that hold the address of data. GNU
/// ld's tree has code pages, and lld's has strings and data in an order of
/// their own.
pub fn write(types: &[Typed<'_>], gnu: bool) -> Option<(Vec<u8>, Vec<usize>)> {
    let mut out = Vec::new();
    let mut texts = Vec::new();
    let mut leaves = Vec::new();
    directories(&mut out, &mut texts, &mut leaves, types, gnu).ok()?;
    pad(&mut out, 4).ok()?;
    data_entries(&mut out, types, &mut leaves, gnu).ok()?;
    let mut relocations = Vec::with_capacity(leaves.len());
    for leaf in &leaves {
        relocations.push(leaf.at);
    }
    if !gnu {
        texts.sort_by_key(|text| text.order);
        leaves.sort_by_key(|leaf| leaf.order);
    }
    // LLD and GNU ld store name strings after every data entry.
    strings(&mut out, types, &texts).ok()?;
    // LLD's separate .rsrc$02 contribution begins at sixteen-byte alignment.
    if !gnu {
        pad(&mut out, 16).ok()?;
    }
    contents(&mut out, types, &leaves).ok()?;
    Some((out, relocations))
}
