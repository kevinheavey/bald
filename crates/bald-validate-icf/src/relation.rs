//! A proposed partition avoids searching for a fixed point. Check each
//! member against one peer in its class. For each corresponding field,
//! require identical type and target position within the same class.
//! All classes are checked, so this also works for recursive cycles.
use crate::{Bad, Error, Input, Locations, Unsupported, resolved};
use bald_validate_bindings::Bindings;
use bald_validate_elf::{Elf, Section};
use bald_validate_got::fields::width;
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Target<'a> {
    Class(u64),
    IndirectClass(u64, u64),
    Exact(Input),
    Indirect(Input, u64),
    Atom(&'a [u8], u64, bool),
    Boundary(&'a [u8], u8),
    Import(&'a [u8], u8, u8),
}

// Unrelated offsets in two merge sections can select the same literal.
// Compare the complete input atom here. The independent pool and field
// proofs must still place it and recover the same address for each user.
fn literal<'a>(s: &Section<'a>, value: u64, section_symbol: bool, addend: i64) -> Result<(Target<'a>, i128), Error> {
    let strings = s.flags & 32 != 0;
    let width = s.entsize;
    let offset = if section_symbol { value.checked_add_signed(addend) } else { Some(value) };
    let Some(offset) = offset.filter(|&n| n < s.data.len() as u64 && width != 0) else {
        return Err(Unsupported("bad folded literal offset".into()));
    };
    let mut start = (offset - offset % width) as usize;
    let width = usize::try_from(width).map_err(|_| Unsupported("literal width overflow".into()))?;
    let mut end = start.checked_add(width).ok_or("literal overflow")?;
    if strings {
        let zero = |word: &[u8]| word.iter().all(|&b| b == 0);
        while start >= width && !zero(&s.data[start - width..start]) {
            start -= width;
        }
        while end <= s.data.len() && !zero(&s.data[end - width..end]) {
            end = end.checked_add(width).ok_or("literal overflow")?;
        }
    }
    let bytes = s.data.get(start..end).ok_or("truncated folded literal")?;
    let delta = i128::from(offset - start as u64) + if section_symbol { 0 } else { i128::from(addend) };
    Ok((Target::Atom(bytes, s.entsize, strings), delta))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Field<'a> {
    start: usize,
    end: usize,
    kind: u32,
    target: Target<'a>,
    delta: i128,
}

type Fields<'a> = BTreeMap<Input, Vec<Field<'a>>>;

fn describe(f: &Field<'_>, objects: &[Elf<'_>]) -> String {
    let target = match f.target {
        Target::Class(pc) | Target::IndirectClass(pc, _) => format!("fold class at {pc:#x}"),
        Target::Exact(id) | Target::Indirect(id, _) => objects[id.0].sections.get(id.1).map_or_else(
            || format!("special input {id:?}"),
            |s| format!("input {id:?} {:?} size {}", String::from_utf8_lossy(s.name), s.size),
        ),
        Target::Atom(_, _, _) => "pooled atom".into(),
        Target::Import(n, _, _) | Target::Boundary(n, _) => format!("{:?}", String::from_utf8_lossy(n)),
    };
    format!("type {} at {:#x}, {target} offset {}", f.kind, f.start, f.delta)
}

pub(super) fn fields<'a>(
    objects: &[Elf<'a>],
    bindings: &Bindings<'_>,
    locations: &Locations,
    hosted: bool,
) -> Result<Fields<'a>, Error> {
    let mut fields = Fields::new();
    for (file, obj) in objects.iter().enumerate() {
        for r in &obj.relas {
            let input = (file, r.section);
            if !locations.contains_key(&input) {
                continue;
            }
            let got = hosted && matches!(r.kind, 9 | 41 | 42);
            let tls = hosted && matches!(r.kind, 19..=21);
            if !got && !tls && !matches!(r.kind, 1 | 2 | 4 | 10 | 11 | 18 | 23 | 24) {
                return Err(Unsupported(format!("ICF field type {}", r.kind)));
            }
            let size = width(r.kind).ok_or_else(|| Unsupported(format!("ICF field width {}", r.kind)))?;
            let sym = obj.symbols[r.symbol];
            // Compare PLT and GOT imports by name and binding. The client
            // still has to check each relocated field and its destination.
            let (target, delta) = if hosted && sym.section == 0 && sym.bind != 0 && !bindings.defines(sym.name) {
                // The input-derived registry extent fixes the address later.
                // Do not conflate a start with a stop, or two distinct names.
                if (r.kind, r.addend, sym.bind, sym.kind, sym.value, sym.size) == (2, -4, 1, 0, 0, 0)
                    && matches!(sym.vis, 0 | 2)
                    && bald_validate_startup::registry_name(sym.name).is_some()
                {
                    (Target::Boundary(sym.name, sym.vis), i128::from(r.addend))
                } else if r.kind != 4 && !got || sym.vis != 0 || sym.name.is_empty() || sym.value != 0 || sym.size != 0
                {
                    return Err(Unsupported(format!(
                        "nonordinary ICF import {:?} at {input:?}+{:#x}, relocation {}",
                        String::from_utf8_lossy(sym.name),
                        r.offset,
                        r.kind
                    )));
                } else {
                    (Target::Import(sym.name, sym.bind, sym.kind), i128::from(r.addend))
                }
            } else {
                let Some((id, value)) = resolved(objects, bindings, file, r.symbol)? else {
                    return Err(Unsupported("unresolved ICF target".into()));
                };
                // Indirect references need the same definition offset and
                // addend separately, even if their sum would be identical.
                let delta = i128::from(value) + i128::from(r.addend);
                if let Some(loc) = locations.get(&id) {
                    if got || tls {
                        (Target::IndirectClass(loc.address, value), delta)
                    } else {
                        (Target::Class(loc.address), delta)
                    }
                } else if got || tls {
                    (Target::Indirect(id, value), delta)
                } else if hosted && let Some(s) = objects[id.0].sections.get(id.1).filter(|s| s.flags & 0x12 == 0x12) {
                    literal(s, value, sym.kind == 3, r.addend)?
                } else {
                    (Target::Exact(id), delta)
                }
            };
            let start = usize::try_from(r.offset).map_err(|_| Unsupported("field offset overflow".into()))?;
            let end = start
                .checked_add(size)
                .filter(|&n| n <= obj.sections[r.section].data.len())
                .ok_or_else(|| Unsupported("field outside code".into()))?;
            fields.entry(input).or_default().push(Field { start, end, kind: r.kind, target, delta });
        }
    }
    for fields in fields.values_mut() {
        fields.sort_unstable_by_key(|r| r.start);
        if fields.windows(2).any(|p| p[0].end > p[1].start) {
            return Err(Unsupported("overlapping ICF fields".into()));
        }
    }
    Ok(fields)
}

pub(super) fn check(objects: &[Elf<'_>], fields: &Fields<'_>, members: &[Input]) -> Result<(), Error> {
    let bytes = |(file, idx): Input| objects[file].sections[idx].data;
    let first = members[0];
    let first_fields = fields.get(&first);
    for &other in &members[1..] {
        let current = fields.get(&other);
        if first_fields != current {
            let detail = first_fields
                .into_iter()
                .flatten()
                .zip(current.into_iter().flatten())
                .find(|(a, b)| a != b)
                .map_or_else(
                    || "different relocation counts".into(),
                    |(a, b)| format!("{} vs {}", describe(a, objects), describe(b, objects)),
                );
            return Err(Bad(format!(
                "folded sections {first:?} and {other:?} disagree on relocation or target class: {detail}"
            )));
        }
        let a = bytes(first);
        let b = bytes(other);
        let mut cursor = 0;
        for f in current.into_iter().flatten() {
            if a[cursor..f.start] != b[cursor..f.start] {
                return Err(Bad("different ordinary bytes in folded code".into()));
            }
            cursor = f.end;
        }
        if a[cursor..] != b[cursor..] {
            return Err(Bad("different ordinary bytes in folded code".into()));
        }
    }
    Ok(())
}
