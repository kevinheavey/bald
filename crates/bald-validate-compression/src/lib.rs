//! Check embedded DWARF independently of the runtime image. Keep
//! on-disk offsets, sizes and bytes intact for mapping and build-ID checks.
#![forbid(unsafe_code)]
pub mod codec;
pub mod fields;
mod replaced;

use bald_validate_bindings::debug::is_debug;
use bald_validate_elf::{Elf, ReadError, ReadError::Unsupported, Rela, Section};
use bald_validate_invocation::{Driver, Invocation};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct Part<'a> {
    pub(crate) id: (usize, usize),
    pub(crate) source: Section<'a>,
    pub(crate) fields: Vec<Rela>,
}

// Debug-origin relocations remain excluded from the runtime proof. The
// input checker verifies their kinds, bounds, targets and disjointness.
fn check_bytes(output: &Section<'_>, parts: &[Part<'_>], pending: &mut fields::Pending) -> Result<(), ReadError> {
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
        pending.offsets.insert(part.id, used + pad as u64);
        let mut start = 0;
        for &r in &part.fields {
            let end = usize::try_from(r.offset).map_err(|_| "DWARF offset overflow")?;
            if data.get(start..end).is_none() || data[start..end] != part.source.data[start..end] {
                return Err("changed DWARF bytes before relocation".into());
            }
            let width = replaced::width(r.kind)?;
            start = end.checked_add(width).filter(|&n| n <= data.len()).ok_or("invalid DWARF field")?;
            let mut bytes = [0; 8];
            bytes[..width].copy_from_slice(&data[end..start]);
            pending.rows.push((part.id.0, r, u64::from_le_bytes(bytes)));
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
fn check_strings(output: &Section<'_>, parts: &[Part<'_>], replaced: bool) -> Result<(), ReadError> {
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
    // A re-placing link keeps the strings of the contributions it replaced.
    if !replaced && !actual.is_subset(&expected)
        || expected.iter().any(|s| !actual.range::<Vec<u8>, _>(s..).next().is_some_and(|v| v.starts_with(s)))
    {
        return Err("wrong merged DWARF strings".into());
    }
    Ok(())
}

pub fn prepare(
    out: &Elf<'_>,
    command: Option<&Invocation>,
    objects: &[Elf<'_>],
    inputs: &[&[u8]],
    stripped: bool,
) -> Result<fields::Fields, ReadError> {
    let mode =
        command.and_then(|cmd| cmd.unchecked.iter().rev().find_map(|f| bald_validate_invocation::compression(f)));
    let codec = match mode {
        Some("zstd") => Some(codec::Codec::Zstd),
        Some("zlib") => Some(codec::Codec::Zlib),
        _ => None,
    };
    let compressed = codec.is_some();
    if stripped || command.is_some_and(|c| c.unchecked.iter().any(|f| f == "--strip-debug")) {
        if command.is_some() && out.sections.iter().any(|s| s.flags & 2 == 0 && s.name.starts_with(b".debug_")) {
            return Err("debug section retained after stripping".into());
        }
        return Ok(fields::Fields::default());
    }
    if !compressed && out.sections.iter().any(|s| s.flags & codec::COMPRESSED != 0) {
        return Err("unexpected compressed DWARF".into());
    }
    // The separate-file validator checks the companion named by .gnu_debuglink.
    if !compressed && out.sections.iter().any(|s| s.name == b".gnu_debuglink") && !out.sections.iter().any(is_debug) {
        return Ok(fields::Fields::default());
    }
    if !compressed && !objects.iter().any(|o| o.sections.iter().any(is_debug)) {
        return Ok(fields::Fields::default());
    }
    let mut pending = fields::Pending::default();
    // A re-placing link appends edited contributions and empties the old.
    let replaced = out.sections.iter().any(|s| s.name.starts_with(b".bald."));
    let mut deferred = Vec::new();
    let mut expected = BTreeMap::<_, Vec<Part<'_>>>::new();
    // LLD keeps an output section whose inputs are all empty (GNU ld drops it).
    let mut empty = BTreeSet::new();
    // Account for inter-object alignment gaps, without trusting alignments
    // or sizes from the compressed output to bound allocation.
    let budget = inputs
        .iter()
        .try_fold(0u64, |sum, bytes| sum.checked_add(bytes.len() as u64))
        .ok_or_else(|| Unsupported("inputs too large".into()))?;
    for (file, obj) in objects.iter().enumerate() {
        let mut fields = BTreeMap::<_, Vec<_>>::new();
        for r in &obj.relas {
            if obj.sections.get(r.section).is_some_and(is_debug) {
                fields.entry(r.section).or_default().push(*r);
            }
        }
        for (index, &source) in obj.sections.iter().enumerate().filter(|(_, s)| is_debug(s)) {
            if source.size == 0 {
                empty.insert(source.name);
                continue;
            }
            let mut fields = fields.remove(&index).unwrap_or_default();
            fields.sort_unstable_by_key(|r| r.offset);
            expected.entry(source.name).or_default().push(Part { id: (file, index), source, fields });
        }
    }

    let mut storage = Vec::new();
    let mut sections = out.sections.clone();
    let align = if command.is_none_or(|cmd| cmd.driver == Driver::Gnu) { 8 } else { 1 };
    if let Some(codec) = codec {
        codec::expand(&mut sections, &mut storage, budget, align, codec)?;
    }
    for (output, (raw, section)) in out.sections.iter().zip(&sections).enumerate() {
        if !section.name.starts_with(b".debug_") || section.flags & 2 != 0 {
            continue;
        }
        if section.size == 0 && !expected.contains_key(section.name) && empty.contains(section.name) {
            continue;
        }
        let parts = expected.remove(section.name).ok_or_else(|| {
            format!("unexpected or duplicate DWARF section {:?}", String::from_utf8_lossy(section.name))
        })?;
        if !is_debug(section)
            || parts.iter().any(|p| p.source.flags != section.flags)
            || parts.iter().map(|p| p.source.align.max(1)).max() != Some(section.align)
        {
            return Err("wrong DWARF section metadata".into());
        }
        if raw.flags & codec::COMPRESSED != 0 {
            if raw.size >= section.size {
                return Err("compressed DWARF did not shrink".into());
            }
        } else if let Some(codec) = codec
            && codec.shrinks(section.data)?
        {
            return Err("missing requested DWARF compression".into());
        }
        if section.flags & 0x10 != 0 {
            check_strings(section, &parts, replaced)?;
        } else if replaced && codec.is_none() {
            let mut cold = fields::Pending::default();
            if check_bytes(section, &parts, &mut cold).is_ok() {
                pending.offsets.extend(cold.offsets);
                pending.rows.extend(cold.rows);
            } else {
                deferred.push((output, parts));
            }
        } else {
            check_bytes(section, &parts, &mut pending)?;
        }
    }
    if !expected.is_empty() {
        return Err("missing DWARF section".into());
    }
    if !deferred.is_empty() {
        replaced::locate(objects, &sections, deferred, &mut pending)?;
    }
    pending.resolve(objects, &sections)
}
