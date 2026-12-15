//! Named sections, patchable function entries and XRay tables. Preserve
//! each input contribution and the padding between differently aligned records.
use bald_validate_elf::{Elf, ReadError, is_identifier};
use bald_validate_groups::{named, permissions, registry, xray};
use bald_validate_mapping::data_limit;
use bald_validate_startup::{is_data_limit, registry_name};
use std::collections::{BTreeMap, BTreeSet};

type Placement = ((usize, usize), usize, u64);

pub fn locate(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    dead: &bald_validate_bindings::gc::Discarded,
    address: impl Fn((usize, usize)) -> Option<u64>,
) -> Result<Vec<Placement>, ReadError> {
    let client = image.kind == 3 || bald_validate_elf::dynamic::is_client(image);
    let valid = |s: &bald_validate_elf::Section<'_>| {
        if client {
            named(s) || xray(s).is_some() && registry(s)
        } else {
            (image.kind == 2 || xray(s).is_some()) && registry(s)
        }
    };
    let mut inputs = BTreeMap::<_, Vec<_>>::new();
    for (file, obj) in objects.iter().enumerate() {
        for (idx, s) in obj.sections.iter().enumerate().filter(|(_, s)| is_identifier(s.name)) {
            if !valid(s) {
                return Err(ReadError::Unsupported("invalid named input section".into()));
            }
            if !dead.contains(&(file, idx)) {
                inputs.entry(s.name).or_default().push(((file, idx), s));
            }
        }
    }
    let mut placements = Vec::new();
    for (output, s) in image.sections.iter().enumerate().filter(|(_, s)| is_identifier(s.name)) {
        let mut parts = inputs.remove(s.name).ok_or("unexplained or duplicate output registry")?;
        if !permissions(s, parts.iter().map(|(_, input)| *input)) {
            return Err("wrong registry permissions or ordering".into());
        }
        if s.flags & 0x80 != 0 {
            parts.sort_by_key(|((file, _), part)| address((*file, part.link)));
        }
        if !valid(s) || !s.addr.is_multiple_of(s.align) || Some(s.align) != parts.iter().map(|(_, p)| p.align).max() {
            return Err("invalid output registry metadata".into());
        }
        let mut end = 0u64;
        for (id, part) in parts {
            let start = end.checked_next_multiple_of(part.align).ok_or("registry alignment overflow")?;
            let previous = end as usize;
            end = start.checked_add(part.size).ok_or("registry extent overflow")?;
            let gap = s.data.get(previous..start as usize).ok_or("short registry")?;
            let padded = if s.flags & 4 != 0 {
                bald_validate_placement::ordinary::code_alignment_padding(gap)
            } else {
                gap.iter().all(|&b| b == 0)
            };
            if end > s.size || !padded {
                return Err("short registry or wrong padding".into());
            }
            placements.push((id, output, s.addr.checked_add(start).ok_or("registry address overflow")?));
        }
        if end != s.size {
            return Err("wrong registry extent".into());
        }
    }
    if !inputs.is_empty() {
        return Err("missing output registry".into());
    }
    Ok(placements)
}

/// Derive the requested boundaries from checked ranges, before consulting
/// any output symbol. Regular definitions retain their ordinary binding.
pub fn bounds<'a>(
    objects: &[Elf<'a>],
    image: &Elf<'_>,
    stripped: bool,
    bindings: &bald_validate_bindings::Bindings<'_>,
) -> Result<BTreeMap<&'a [u8], u64>, ReadError> {
    let client = bald_validate_elf::dynamic::is_client(image);
    let registries: BTreeMap<_, _> = image
        .sections
        .iter()
        .enumerate()
        .filter(|(_, s)| is_identifier(s.name) && (s.flags & 1 == 0 && registry(s) || client && named(s)))
        .map(|(i, s)| (s.name, (i, s)))
        .collect();
    let symbols = || objects.iter().flat_map(|o| &o.symbols);
    let mut expected = BTreeMap::new();
    let mut hidden = BTreeSet::new();
    for sym in symbols() {
        if is_data_limit(sym.name) && sym.section == 0 && sym.bind == 1 && !bindings.defines(sym.name) {
            if sym.vis != 0 || (sym.kind, sym.value, sym.size) != (0, 0, 0) {
                return Err(ReadError::Unsupported("nonstandard data limit use".into()));
            }
            if let std::collections::btree_map::Entry::Vacant(slot) = expected.entry(sym.name) {
                slot.insert(data_limit(image, sym.name)?);
            }
            continue;
        }
        let Some(name) = registry_name(sym.name) else { continue };
        let &(section, s) =
            registries.get(name).ok_or_else(|| ReadError::Unsupported("boundary without a live registry".into()))?;
        // The strictest visibility among input references wins. A hidden
        // boundary is local to the executable, even with --export-dynamic.
        if sym.vis == 2 && client && named(s) {
            hidden.insert(sym.name);
        } else if sym.vis != 0 {
            return Err(ReadError::Unsupported("unexpected registry visibility".into()));
        }
        if !(sym.bind == 1 || sym.bind == 2 && xray(s).is_some())
            || (sym.section, sym.kind, sym.value, sym.size) != (0, 0, 0, 0)
        {
            return Err(ReadError::Unsupported("expected a global registry reference".into()));
        }
        let value = if sym.name.starts_with(b"__stop_") {
            s.addr.checked_add(s.size).ok_or("registry boundary overflow")?
        } else {
            s.addr
        };
        expected.insert(sym.name, (section, value));
    }
    if symbols().any(|s| s.bind != 1 && is_data_limit(s.name) && expected.contains_key(s.name)) {
        return Err(ReadError::Unsupported("mixed boundary bindings".into()));
    }
    let mut seen = BTreeSet::new();
    for s in image.symbols.iter().filter(|s| registry_name(s.name).is_some() || expected.contains_key(s.name)) {
        let (bind, vis) = if is_data_limit(s.name) {
            (1, 0)
        } else if hidden.contains(s.name) {
            (0, 2)
        } else {
            (1, 3)
        };
        if stripped
            || !seen.insert(s.name)
            || (s.bind, s.kind, s.vis, s.size) != (bind, 0, vis, 0)
            || expected.get(s.name) != Some(&(s.section, s.value))
        {
            return Err(format!("invalid output boundary {}", String::from_utf8_lossy(s.name)).into());
        }
    }
    if !stripped && seen.len() != expected.len() {
        return Err("missing output boundary".into());
    }
    Ok(expected.into_iter().map(|(name, (_, value))| (name, value)).collect())
}
