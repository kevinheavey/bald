//! Read-only C registries and patchable function entry tables. Preserve each
//! input contribution and the padding between differently aligned records.
use bald_validate_elf::{Elf, ReadError, Section, is_identifier};
use bald_validate_groups::PATCHABLE;
use bald_validate_startup::{is_data_limit, registry_name};
use std::collections::{BTreeMap, BTreeSet};

type Placement = ((usize, usize), usize, u64);

fn valid(s: &Section<'_>) -> bool {
    let attrs = if s.name == PATCHABLE {
        s.align == 8 && s.size.is_multiple_of(8) && (s.flags == 3 && s.link == 0 || s.flags == 0x83 && s.link != 0)
    } else {
        s.flags == 2 && s.link == 0
    };
    attrs
        && (s.kind, s.info, s.entsize) == (1, 0, 0)
        && s.size != 0
        && s.size == s.data.len() as u64
        && s.align.is_power_of_two()
}

pub fn locate(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    dead: &bald_validate_bindings::gc::Discarded,
    address: impl Fn((usize, usize)) -> Option<u64>,
) -> Result<Vec<Placement>, ReadError> {
    let mut inputs = BTreeMap::<_, Vec<_>>::new();
    for (file, obj) in objects.iter().enumerate() {
        for (idx, s) in obj.sections.iter().enumerate().filter(|(_, s)| is_identifier(s.name)) {
            if !valid(s) || image.kind != 2 || bald_validate_elf::dynamic::is_client(image) {
                return Err(ReadError::Unsupported("expected a static registry".into()));
            }
            if !dead.contains(&(file, idx)) {
                inputs.entry(s.name).or_default().push(((file, idx), s));
            }
        }
    }
    let mut placements = Vec::new();
    for (output, s) in image.sections.iter().enumerate().filter(|(_, s)| is_identifier(s.name)) {
        let mut parts = inputs.remove(s.name).ok_or("unexplained or duplicate output registry")?;
        if parts.iter().any(|(_, input)| input.flags != s.flags) {
            return Err("wrong registry permissions or ordering".into());
        }
        if s.name == PATCHABLE && s.flags == 0x83 {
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
            if end > s.size || s.data[previous..start as usize].iter().any(|&b| b != 0) {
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

// Restrict default-script data limits to a last, nonempty .data or
// .bss. In particular, never guess a fallback for an absent section.
fn data_limit(image: &Elf<'_>, name: &[u8]) -> Result<(usize, u64), ReadError> {
    let initialized = name == b"_edata";
    let (section, s) = image
        .sections
        .iter()
        .enumerate()
        .filter(|(_, s)| s.size != 0 && s.flags & 2 != 0 && (!initialized || s.kind != 8))
        .max_by_key(|(_, s)| s.addr)
        .filter(|(_, s)| {
            image.kind == 2
                && !bald_validate_elf::dynamic::is_client(image)
                && s.flags == 3
                && if initialized { s.name == b".data" && s.kind == 1 } else { s.name == b".bss" && s.kind == 8 }
        })
        .ok_or_else(|| ReadError::Unsupported("expected static data limit".into()))?;
    let value =
        if name == b"__bss_start" { s.addr } else { s.addr.checked_add(s.size).ok_or("data limit overflow")? };
    Ok((section, value))
}

/// Derive the requested boundaries from checked ranges, before consulting
/// any output symbol. Regular definitions retain their ordinary binding.
pub fn bounds<'a>(
    objects: &[Elf<'a>],
    image: &Elf<'_>,
    stripped: bool,
    bindings: &bald_validate_bindings::Bindings<'_>,
) -> Result<BTreeMap<&'a [u8], u64>, ReadError> {
    let registries: BTreeMap<_, _> = image
        .sections
        .iter()
        .enumerate()
        .filter(|(_, s)| is_identifier(s.name) && s.flags == 2 && valid(s))
        .map(|(i, s)| (s.name, (i, s)))
        .collect();
    let symbols = || objects.iter().flat_map(|o| &o.symbols);
    let mut expected = BTreeMap::new();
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
        if (sym.bind, sym.vis, sym.section, sym.kind, sym.value, sym.size) != (1, 0, 0, 0, 0, 0) {
            return Err(ReadError::Unsupported("expected a global registry reference".into()));
        }
        let &(section, s) = registries
            .get(name)
            .ok_or_else(|| ReadError::Unsupported("boundary without a read-only registry".into()))?;
        let value = if sym.name.starts_with(b"__stop_") {
            s.addr.checked_add(s.size).ok_or("registry boundary overflow")?
        } else {
            s.addr
        };
        expected.insert(sym.name, (section, value));
    }
    if !expected.is_empty() && symbols().any(|s| s.bind != 1 && expected.contains_key(s.name)) {
        return Err(ReadError::Unsupported("mixed boundary bindings".into()));
    }
    let mut seen = BTreeSet::new();
    for s in image.symbols.iter().filter(|s| registry_name(s.name).is_some() || expected.contains_key(s.name)) {
        let vis = if is_data_limit(s.name) { 0 } else { 3 };
        if stripped
            || !seen.insert(s.name)
            || (s.bind, s.kind, s.vis, s.size) != (1, 0, vis, 0)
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
