//! Placement witnesses for moved functions, without relying on output
//! symbol order or assuming local names are unique across objects.
use bald_validate_elf::{Elf, Symbol};
use std::collections::BTreeMap;

type Id = (usize, usize);
type Hints = BTreeMap<Id, (usize, u64)>;

fn key<'a>(s: &Symbol<'a>, lld: bool) -> Option<(bool, &'a [u8])> {
    // LLD localizes a hidden global and retains its visibility.
    let local = s.bind == 0 && !(lld && s.vis == 2);
    (s.section != 0 && s.kind <= 2 && !s.name.is_empty() && !(local && s.name.starts_with(b".L")))
        .then_some((local, s.name))
}

/// Use non-relocated bytes only. A proposal never excuses the caller
/// from rechecking the full body and every relocation at that location.
pub fn local_body(obj: &Elf<'_>, input: &Symbol<'_>, image: &Elf<'_>, candidate: &Symbol<'_>) -> bool {
    if input.kind != 2
        || input.size == 0
        || input.bind != 0
        || candidate.bind != 0
        || (input.name, input.size, input.kind, input.vis)
            != (candidate.name, candidate.size, candidate.kind, candidate.vis)
    {
        return false;
    }
    let body = |s: &Symbol<'_>, address: u64, len: usize| {
        let start = usize::try_from(s.value.checked_sub(address)?).ok()?;
        let end = start.checked_add(usize::try_from(s.size).ok()?)?;
        (end <= len).then_some(start..end)
    };
    let Some(src) = obj.sections.get(input.section) else { return false };
    let Some(dest) = image.sections.get(candidate.section) else { return false };
    let Some(before) = body(input, src.addr, src.data.len()) else { return false };
    let Some(after) = body(candidate, dest.addr, dest.data.len()) else { return false };
    let (a, b) = (&src.data[before], &dest.data[after]);
    let Some(limit) = input.value.checked_add(input.size) else { return false };
    let mut spans = Vec::new();
    for r in obj.relas.iter().filter(|r| r.section == input.section) {
        let width = match r.kind {
            1 | 18 | 24 => 8,
            2 | 4 | 10 | 11 | 23 | 41 | 42 => 4,
            _ => return false,
        };
        let Some(end) = r.offset.checked_add(width) else { return false };
        if end <= input.value || r.offset >= limit {
            continue;
        }
        if r.offset < input.value || end > limit {
            return false;
        }
        spans.push(((r.offset - input.value) as usize, (end - input.value) as usize));
    }
    spans.sort_unstable();
    let mut cursor = 0;
    for (start, end) in spans {
        if cursor > start || a[cursor..start] != b[cursor..start] {
            return false;
        }
        cursor = end;
    }
    a[cursor..] == b[cursor..]
}

pub fn placements(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    live: &BTreeMap<Id, &'static [u8]>,
    lld: bool,
) -> Result<Hints, String> {
    let mut hints = BTreeMap::new();
    for (file, obj) in objects.iter().enumerate() {
        for s in &obj.symbols {
            let input = (file, s.section);
            if live.contains_key(&input)
                && let Some(k) = key(s, lld)
            {
                hints.entry(k).or_insert_with(Vec::new).push((input, s));
            }
        }
    }
    let mut emitted = BTreeMap::new();
    for s in &image.symbols {
        if let Some(k) = key(s, lld)
            && hints.contains_key(&k)
        {
            emitted.entry(k).or_insert_with(Vec::new).push(s);
        }
    }
    let mut locations = Hints::new();
    for (k, group) in hints {
        let repeated = group.len() > 1;
        if repeated && !k.0 {
            continue;
        }
        for (id, s) in group {
            let mut proposed = emitted
                .get(&k)
                .into_iter()
                .flatten()
                .filter(|sym| !repeated || local_body(&objects[id.0], s, image, sym));
            let Some(sym) = proposed.next() else {
                if repeated {
                    continue;
                }
                let kind = if s.kind == 2 { "function" } else { "symbol" };
                return Err(format!("missing live {kind} {:?}", String::from_utf8_lossy(s.name)));
            };
            if proposed.next().is_some() {
                if repeated {
                    continue;
                }
                return Err(format!("duplicate placement anchor {:?}", String::from_utf8_lossy(s.name)));
            }
            let address = sym.value.checked_sub(s.value).ok_or("anchor underflow")?;
            let location = (sym.section, address);
            let bind = if lld && s.vis == 2 { 0 } else { s.bind };
            if (sym.bind, sym.kind, sym.size, sym.vis) != (bind, s.kind, s.size, s.vis)
                || locations.insert(id, location).is_some_and(|other| other != location)
            {
                return Err(format!("inconsistent placement anchor {:?}", String::from_utf8_lossy(s.name)));
            }
        }
    }
    Ok(locations)
}
