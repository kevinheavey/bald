//! Preserve features of retained code and add requirements of new bodies.
use bald_wasm_binary::binary::{Reader, name, section, uint};
use bald_wasm_object::object::{FeaturePolicy, Object};
use bald_wasm_replace_image::{Image, edit::Writes};
use std::collections::BTreeSet;

type Shifts = [(Option<usize>, u64); 2];

pub fn merge<'a>(
    image: &Image<'_>,
    bytes: &[u8],
    writes: &mut Writes,
    (size, names_end): (u64, Option<usize>),
    inputs: impl Iterator<Item = &'a Object<'a>>,
    enabled: bool,
) -> Result<(u64, Shifts), String> {
    let delta = size.wrapping_sub(bytes.len() as u64);
    let mut shifts = [(None, 0), (names_end, delta)];
    if !enabled {
        return Ok((size, shifts));
    }
    let mut features = BTreeSet::new();
    let mut start = bytes.len();
    let mut end = start;
    for &s in image.sections.iter().filter(|s| s.id == 0) {
        if let Some((b"target_features", contents)) = bald_wasm_room::custom_name(bytes, s) {
            start = s.start;
            end = s.end;
            let mut r = Reader::new(&bytes[contents..end]);
            for _ in 0..r.u32().map_err(|e| e.to_string())? {
                if r.byte().map_err(|e| e.to_string())? != b'+' {
                    return Err("unexpected feature policy".into());
                }
                features.insert(r.name_ref().map_err(|e| e.to_string())?);
            }
            break;
        }
    }
    let count = features.len();
    for object in inputs {
        for (policy, feature) in &object.features {
            if *policy == FeaturePolicy::Used {
                features.insert(feature.as_str());
            }
        }
    }
    if count == features.len() {
        return Ok((size, shifts));
    }
    let mut payload = Vec::new();
    name(&mut payload, "target_features");
    uint(&mut payload, features.len() as u32);
    for feature in features {
        payload.push(b'+');
        name(&mut payload, feature);
    }
    let mut replacement = Vec::new();
    section(&mut replacement, 0, &payload);
    let growth = replacement.len().checked_sub(end - start).ok_or("unexpected feature section padding")?;
    shifts[0] = (Some(end), growth as u64);
    if let Some(names_end) = names_end {
        if start < names_end {
            return Err("features precede names".into());
        }
        // Appending code has already copied the tail following the name section.
        let (_, tail) = writes.last_mut().ok_or("missing name section edit")?;
        let offset = tail.len() - (bytes.len() - start);
        tail.splice(offset..offset + end - start, replacement);
    } else {
        replacement.extend_from_slice(&bytes[end..]);
        writes.push((start as u64, replacement));
    }
    Ok((size + growth as u64, shifts))
}
