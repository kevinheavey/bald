//! A proposed partition avoids searching for a fixed point. Check each
//! member against one peer in its class. For each corresponding field,
//! require identical type and target position within the same class.
//! All classes are checked, so this also works for recursive cycles.
use crate::{Bad, Error, Input, Locations, Unsupported, resolved};
use bald_validate_bindings::Bindings;
use bald_validate_elf::Elf;
use bald_validate_got::fields::width;
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    Code(u64),
    Exact(Input),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Field {
    start: usize,
    end: usize,
    kind: u32,
    target: Target,
    delta: i128,
}

type Fields = BTreeMap<Input, Vec<Field>>;
pub(super) fn fields(objects: &[Elf<'_>], bindings: &Bindings<'_>, locations: &Locations) -> Result<Fields, Error> {
    let mut fields = Fields::new();
    for (file, obj) in objects.iter().enumerate() {
        for r in &obj.relas {
            let input = (file, r.section);
            if !locations.contains_key(&input) {
                continue;
            }
            if !matches!(r.kind, 1 | 2 | 4 | 10 | 11 | 18 | 23 | 24) {
                return Err(Unsupported(format!("ICF field type {}", r.kind)));
            }
            let size = width(r.kind).ok_or_else(|| Unsupported(format!("ICF field width {}", r.kind)))?;
            let Some((id, value)) = resolved(objects, bindings, file, r.symbol)? else {
                return Err(Unsupported("unresolved ICF target".into()));
            };
            let target = match locations.get(&id) {
                Some(loc) => Target::Code(loc.address),
                None => Target::Exact(id),
            };
            let start = usize::try_from(r.offset).map_err(|_| Unsupported("field offset overflow".into()))?;
            let end = start
                .checked_add(size)
                .filter(|&n| n <= obj.sections[r.section].data.len())
                .ok_or_else(|| Unsupported("field outside code".into()))?;
            fields.entry(input).or_default().push(Field {
                start,
                end,
                kind: r.kind,
                target,
                delta: i128::from(value) + i128::from(r.addend),
            });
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

pub(super) fn check(objects: &[Elf<'_>], fields: &Fields, members: &[Input]) -> Result<(), Error> {
    let bytes = |(file, idx): Input| objects[file].sections[idx].data;
    let first = members[0];
    let first_fields = fields.get(&first);
    for &other in &members[1..] {
        let current = fields.get(&other);
        if first_fields != current {
            return Err(Bad(format!(
                "folded functions {first:?} and {other:?} disagree on relocation or target class"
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
