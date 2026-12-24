//! The name section of an image a re-placing WebAssembly patch edits.
use bald_binary_write::write_uleb128 as leb;
use bald_wasm_replace_image::Image;
use bald_wasm_replace_image::edit::Writes;
use bald_wasm_room::uleb;
use hashbrown::{HashMap, HashSet};
use std::borrow::Cow;

fn leb_len(value: u64) -> usize {
    (64 - (value | 1).leading_zeros() as usize).div_ceil(7)
}

/// Name `object`'s placed functions, each code chunk at its output index
/// (`placed`), as a full link does: by the chunk's debug name, else by the
/// first symbol defining it, demangled unless `demangle` is off.
pub fn names_of<'a>(
    object: &bald_wasm_object::object::Object<'a>,
    placed: impl Iterator<Item = (usize, u64)>,
    demangle: bool,
    names: &mut Vec<(u64, Cow<'a, str>)>,
) {
    let mut by_chunk: Vec<Option<&'a str>> = vec![None; object.code.len()];
    for s in object.symbols.iter().filter(|s| s.kind == 0 && !s.undefined()) {
        if let Some(slot) = (s.index as usize).checked_sub(object.imports.len()).and_then(|ci| by_chunk.get_mut(ci)) {
            slot.get_or_insert(s.name);
        }
    }
    names.extend(placed.map(|(ci, index)| {
        let debug = object.debug_names.get(&(1, (ci + object.imports.len()) as u32));
        let name = match debug {
            Some(&debug) => Cow::Borrowed(debug),
            None => {
                bald_wasm_metadata::metadata::display_name(by_chunk.get(ci).copied().flatten().unwrap_or(""), demangle)
            }
        };
        (index, name)
    }));
}

/// Name the functions a patch placed (`named`): the appended ones, at
/// `appended` and past, at the end of the function names; ones that took
/// existing slots by their names; and forget those in `gone`. Returns the output's new size, and where
/// the rewritten name section ends in the image as it was, past which every
/// byte moves by the difference of the sizes; or neither, unchanged.
pub fn rename(
    image: &Image<'_>,
    bytes: &[u8],
    appended: u64,
    (named, gone): (&[(u64, Cow<'_, str>)], &HashSet<u64>),
    writes: &mut Writes,
) -> Result<(u64, Option<usize>), String> {
    let functions = u64::from(image.import_count) + appended;
    let existing: HashMap<u64, &str> =
        named.iter().map(|(i, n)| (*i, n.as_ref())).filter(|&(i, _)| i < functions).collect();
    let names = (image.sections.iter().copied())
        .find(|&s| s.id == 0 && bald_wasm_room::custom_name(bytes, s).is_some_and(|(n, _)| n == b"name"));
    let Some(names) = names.filter(|_| !named.is_empty() || !gone.is_empty()) else {
        return match named.iter().any(|&(i, _)| i >= functions) {
            false => Ok((bytes.len() as u64, None)),
            true => Err("no name section".into()),
        };
    };
    let (_, contents) = bald_wasm_room::custom_name(bytes, names).ok_or("no name section")?;
    let mut added: Vec<(u64, &str)> =
        named.iter().map(|(i, n)| (*i, n.as_ref())).filter(|&(i, _)| i >= functions).collect();
    added.sort_unstable_by_key(|&(i, _)| i);
    let mut changed = !added.is_empty();
    let mut rebuilt = Vec::new();
    let mut at = contents;
    while at < names.end {
        let id = bytes[at];
        at += 1;
        let len = uleb(bytes, &mut at).ok_or("names are unreadable")? as usize;
        let end = at + len;
        if id == 1 {
            let mut p = at;
            let n = uleb(bytes, &mut p).ok_or("names are unreadable")?;
            let (mut sub, mut left) = (Vec::new(), 0);
            for _ in 0..n {
                let index = uleb(bytes, &mut p).ok_or("names are unreadable")?;
                let name_len = uleb(bytes, &mut p).ok_or("names are unreadable")? as usize;
                let old = bytes.get(p..p + name_len).ok_or("names are unreadable")?;
                p += name_len;
                if gone.contains(&index) {
                    changed = true;
                    continue;
                }
                left += 1;
                let name = match existing.get(&index) {
                    Some(new) if new.as_bytes() != old => {
                        changed = true;
                        new.as_bytes()
                    }
                    _ => old,
                };
                leb(&mut sub, index);
                leb(&mut sub, name.len() as u64);
                sub.extend(name);
            }
            for &(index, name) in &added {
                leb(&mut sub, index);
                leb(&mut sub, name.len() as u64);
                sub.extend(name.as_bytes());
            }
            rebuilt.push(1);
            let mut count = Vec::new();
            leb(&mut count, left + added.len() as u64);
            leb(&mut rebuilt, (count.len() + sub.len()) as u64);
            rebuilt.extend(count);
            rebuilt.extend(sub);
        } else {
            rebuilt.extend_from_slice(&bytes[at - 1 - leb_len(len as u64)..end]);
        }
        at = end;
    }
    if !changed {
        return Ok((bytes.len() as u64, None));
    }
    let mut section = Vec::new();
    leb(&mut section, 4);
    section.extend(b"name");
    section.extend(rebuilt);
    let mut tail = vec![0];
    leb(&mut tail, section.len() as u64);
    tail.extend(section);
    tail.extend_from_slice(&bytes[names.end..]);
    let size = names.start + tail.len();
    writes.push((names.start as u64, tail));
    Ok((size as u64, Some(names.end)))
}
