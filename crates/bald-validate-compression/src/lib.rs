//! Check embedded zlib DWARF independently of the runtime image. Keep
//! on-disk offsets, sizes and bytes intact for mapping and build-ID checks.
#![forbid(unsafe_code)]
pub mod zlib;

use bald_validate_bindings::debug::is_debug;
use bald_validate_elf::{Elf, ReadError, ReadError::Unsupported, Section};
use bald_validate_invocation::{Driver, Invocation};
use std::collections::{BTreeMap, BTreeSet};

struct Part<'a> {
    source: Section<'a>,
    fields: Vec<(u64, usize)>,
}

// Debug-origin relocations remain excluded from the runtime proof. The
// input checker verifies their kinds, bounds, targets and disjointness.
fn check_bytes(output: &Section<'_>, parts: &[Part<'_>]) -> Result<(), ReadError> {
    let mut rest = output.data;
    let mut used = 0u64;
    for part in parts {
        let align = part.source.align.max(1);
        let pad = used.checked_next_multiple_of(align).ok_or("DWARF alignment overflow")? - used;
        let pad = usize::try_from(pad).map_err(|_| "DWARF padding overflow")?;
        let (gap, tail) = rest.split_at_checked(pad).ok_or("missing DWARF padding")?;
        let (data, tail) = tail.split_at_checked(part.source.data.len()).ok_or("short DWARF contribution")?;
        if gap.iter().any(|&b| b != 0) {
            return Err("nonzero DWARF padding".into());
        }
        let mut start = 0;
        for &(offset, width) in &part.fields {
            let end = usize::try_from(offset).map_err(|_| "DWARF offset overflow")?;
            if data.get(start..end).is_none() || data[start..end] != part.source.data[start..end] {
                return Err("changed DWARF bytes before relocation".into());
            }
            start = end.checked_add(width).filter(|&n| n <= data.len()).ok_or("invalid DWARF field")?;
        }
        if data[start..] != part.source.data[start..] {
            return Err("changed DWARF bytes".into());
        }
        rest = tail;
        used = output.size - rest.len() as u64;
    }
    if !rest.is_empty() {
        return Err("trailing DWARF bytes".into());
    }
    Ok(())
}

// Mergeable debug strings may be shared as suffixes. Reversing the
// strings makes one ordered lookup sufficient for each suffix query.
fn check_strings(output: &Section<'_>, parts: &[Part<'_>]) -> Result<(), ReadError> {
    let strings = |data: &[u8]| {
        data.split_inclusive(|&b| b == 0).map(|s| s.iter().rev().copied().collect::<Vec<_>>()).collect::<BTreeSet<_>>()
    };
    let mut expected = BTreeSet::new();
    for part in parts {
        if !part.fields.is_empty() {
            return Err(Unsupported("relocated mergeable DWARF strings".into()));
        }
        expected.extend(strings(part.source.data));
    }
    let actual = strings(output.data);
    if !actual.is_subset(&expected)
        || expected.iter().any(|s| !actual.range::<Vec<u8>, _>(s..).next().is_some_and(|v| v.starts_with(s)))
    {
        return Err("wrong merged DWARF strings".into());
    }
    Ok(())
}

pub fn read_static<'a>(
    image: &'a [u8],
    command: Option<&Invocation>,
    objects: &[Elf<'_>],
    inputs: &[&[u8]],
) -> Result<Elf<'a>, ReadError> {
    let Some(cmd) = command.filter(|cmd| cmd.unchecked.iter().any(|f| f == bald_validate_invocation::ZLIB)) else {
        return bald_validate_elf::parse(image);
    };
    let out = bald_validate_elf::parse_companion(image)?;
    let mut expected = BTreeMap::<_, Vec<Part<'_>>>::new();
    // Account for inter-object alignment gaps, without trusting alignments
    // or sizes from the compressed output to bound allocation.
    let budget = inputs
        .iter()
        .try_fold(0u64, |sum, bytes| sum.checked_add(bytes.len() as u64))
        .ok_or_else(|| Unsupported("inputs too large".into()))?;
    for obj in objects {
        let mut fields = BTreeMap::<_, Vec<_>>::new();
        for r in &obj.relas {
            if obj.sections.get(r.section).is_some_and(is_debug) {
                let width = match r.kind {
                    1 | 17 => 8,
                    10 | 21 => 4,
                    _ => return Err(Unsupported("DWARF relocation kind".into())),
                };
                fields.entry(r.section).or_default().push((r.offset, width));
            }
        }
        for (index, &source) in obj.sections.iter().enumerate().filter(|(_, s)| is_debug(s) && s.size != 0) {
            let mut fields = fields.remove(&index).unwrap_or_default();
            fields.sort_unstable();
            expected.entry(source.name).or_default().push(Part { source, fields });
        }
    }

    let mut storage = Vec::new();
    let mut sections = out.sections.clone();
    let align = if cmd.driver == Driver::Gnu { 8 } else { 1 };
    zlib::expand(&mut sections, &mut storage, budget, align)?;
    for (raw, section) in out.sections.iter().zip(&sections) {
        if !section.name.starts_with(b".debug_") || section.flags & 2 != 0 {
            continue;
        }
        let parts = expected.remove(section.name).ok_or("unexpected or duplicate DWARF section")?;
        if !is_debug(section)
            || parts.iter().any(|p| p.source.flags != section.flags)
            || parts.iter().map(|p| p.source.align.max(1)).max() != Some(section.align)
        {
            return Err("wrong DWARF section metadata".into());
        }
        if raw.flags & zlib::COMPRESSED != 0 {
            if raw.size >= section.size {
                return Err("compressed DWARF did not shrink".into());
            }
        } else if section.size > 256 * 1024 {
            // Multiple independent shards can change the keep-or-shrink decision.
            return Err(Unsupported("large uncompressed DWARF with zlib requested".into()));
        } else if miniz_oxide::deflate::compress_to_vec_zlib(section.data, 1).len() + 24 < section.data.len() {
            return Err("missing zlib compression".into());
        }
        if section.flags & 0x10 != 0 {
            check_strings(section, &parts)?;
        } else {
            check_bytes(section, &parts)?;
        }
    }
    if !expected.is_empty() {
        return Err("missing DWARF section".into());
    }
    Ok(out)
}
