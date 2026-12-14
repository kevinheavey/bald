//! Preserve every input DWARF byte outside the translated fields. Merged
//! strings may be reordered, so verify membership and exact referenced text.
use crate::{Functions, bad, find, unsupported};
use bald_validate::Error;
use bald_validate_bindings::debug::is_debug;
use bald_validate_elf::{Elf, Rela};
use std::collections::{BTreeMap, BTreeSet};

type Offsets = BTreeMap<usize, usize>;

fn strings(data: &[u8]) -> Result<impl Iterator<Item = &[u8]>, Error> {
    Ok(data.strip_suffix(&[0]).ok_or_else(|| bad("unterminated string table"))?.split(|&b| b == 0))
}

fn string(data: &[u8], offset: usize) -> Result<&[u8], Error> {
    data.get(offset..)
        .and_then(|b| b.split_inclusive(|&v| v == 0).next())
        .filter(|s| s.last() == Some(&0))
        .ok_or_else(|| bad("invalid string reference"))
}

fn field(
    obj: &Elf<'_>,
    debug: &Elf<'_>,
    code: &Functions<'_>,
    offsets: &Offsets,
    r: &Rela,
    bytes: &[u8],
) -> Result<usize, Error> {
    let sym = obj.symbols[r.symbol];
    let section = *obj.sections.get(sym.section).ok_or_else(|| unsupported("expected a defined debug target"))?;
    let addend = usize::try_from(r.addend).map_err(|_| unsupported("negative debug addend"))?;
    if (sym.kind, sym.bind, sym.value) != (3, 0, 0) || addend as u64 > section.size {
        return Err(unsupported("expected a bounded section-symbol reference"));
    }
    if r.kind == 1
        && let Some(f) = code.get(&sym.section)
    {
        let target = if f.start == 0 { 0 } else { f.start + addend as u64 };
        if !bytes.starts_with(&target.to_le_bytes()) {
            return Err(bad("wrong code address in DWARF"));
        }
        return Ok(8);
    }
    if r.kind != 10 || !is_debug(&section) {
        return Err(unsupported("expected DWARF32 offset or 64-bit code address"));
    }
    let raw = bytes.first_chunk::<4>().ok_or_else(|| bad("truncated DWARF offset"))?;
    let actual = u32::from_le_bytes(*raw) as usize;
    if section.flags == 0x30 {
        if string(section.data, addend)? != string(find(debug, section.name)?.data, actual)? {
            return Err(bad("wrong DWARF string"));
        }
    } else if offsets.get(&sym.section).and_then(|base| base.checked_add(addend)) != Some(actual) {
        return Err(bad("wrong DWARF section offset"));
    }
    Ok(4)
}

fn translated(obj: &Elf<'_>, debug: &Elf<'_>, code: &Functions<'_>, offsets: &Offsets) -> Result<usize, Error> {
    let mut fields = 0;
    for (&index, &base) in offsets {
        let s = obj.sections[index];
        let out = find(debug, s.name)?;
        let bytes = &out.data[base..base + s.data.len()];
        let mut rows = obj.relas.iter().filter(|r| r.section == index).collect::<Vec<_>>();
        rows.sort_unstable_by_key(|r| r.offset);
        let mut cursor = 0;
        for r in rows {
            let at = r.offset as usize;
            // debug::exclude in the runtime pass bounded these fields and
            // rejected overlaps before the validator inspected this object.
            if bytes[cursor..at] != s.data[cursor..at] {
                return Err(bad("changed DWARF payload"));
            }
            cursor = at + field(obj, debug, code, offsets, r, &bytes[at..])?;
            fields += 1;
        }
        if bytes[cursor..] != s.data[cursor..] {
            return Err(bad("changed DWARF payload"));
        }
    }
    Ok(fields)
}

pub(super) fn check(objects: &[Elf<'_>], debug: &Elf<'_>, code: &[Functions<'_>]) -> Result<(usize, usize), Error> {
    let mut ends = BTreeMap::new();
    let mut pools = BTreeMap::<_, BTreeSet<_>>::new();
    let (mut count, mut fields) = (0, 0);
    for (obj, code) in objects.iter().zip(code) {
        let mut offsets = Offsets::new();
        for (index, s) in obj.sections.iter().enumerate().filter(|(_, s)| is_debug(s)) {
            let out = find(debug, s.name)?;
            if !is_debug(&out) || s.flags != out.flags || s.align != out.align {
                return Err(bad("inconsistent DWARF section metadata"));
            }
            count += 1;
            if s.flags == 0x30 {
                if obj.relas.iter().any(|r| r.section == index) {
                    return Err(unsupported("relocations inside merged strings"));
                }
                pools.entry(s.name).or_default().extend(strings(s.data)?);
            } else {
                let end = ends.entry(s.name).or_insert(0usize);
                let base =
                    end.checked_next_multiple_of(s.align.max(1) as usize).ok_or_else(|| bad("alignment overflow"))?;
                if !out.data.get(*end..base).is_some_and(|pad| pad.iter().all(|&b| b == 0)) {
                    return Err(bad("invalid DWARF padding"));
                }
                *end = base
                    .checked_add(s.data.len())
                    .filter(|&v| v <= out.data.len())
                    .ok_or_else(|| bad("truncated contribution"))?;
                offsets.insert(index, base);
            }
        }
        fields += translated(obj, debug, code, &offsets)?;
    }
    for out in debug.sections.iter().filter(|s| is_debug(s)) {
        if let Some(mut pending) = pools.remove(out.name) {
            for s in strings(out.data)? {
                if !pending.remove(s) {
                    return Err(bad("duplicate or unexplained merged string"));
                }
            }
            if !pending.is_empty() {
                return Err(bad("missing merged string"));
            }
        } else if ends.remove(out.name) != Some(out.data.len()) {
            return Err(bad("unexplained output DWARF"));
        }
    }
    Ok((count, fields))
}
