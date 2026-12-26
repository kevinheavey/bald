//! Edits a PDB patch makes to whole tables: a module's DBI section
//! contributions, and records of a type stream.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types as types;
use bald_error::implementation::integer_context as int_context;
use bald_pdb_model::Contribution;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

/// Replace re-placed modules' section contributions in the DBI stream's
/// sorted contribution array, which may change length. `moved` names a
/// section whose other contributions moved too, such as the records a
/// re-sorted exception table shifted: (old offset, new offset), sorted.
pub fn replace_contributions(
    par: &bald_par::Par,
    dbi: &mut Vec<u8>,
    module_end: usize,
    contribution_end: usize,
    modules: &[(usize, &[Contribution])],
    moved: &[(u16, &[(u32, u32)])],
) -> Result<()> {
    let replaced: FxHashSet<usize> = modules.iter().map(|m| m.0).collect();
    let old = dbi.get(module_end + 4..contribution_end).context("truncated DBI contributions")?;
    ensure!(old.len().is_multiple_of(28), "unsupported DBI contribution version");
    let key = contribution_key;
    let mut added: Vec<[u8; 28]> =
        modules.iter().flat_map(|(_, list)| list.iter().map(bald_pdb_sections::sections::contribution)).collect();
    if moved.iter().all(|(_, entries)| entries.is_empty()) {
        added.sort_by_key(key);
        if let Some(slots) = matching_slots(par, old.as_chunks::<28>().0, &replaced, &added) {
            let size = u32::try_from(old.len() + 4).map_err(|e| int_context(e, "DBI contributions overflow"))?;
            let rows = dbi[module_end + 4..contribution_end].as_chunks_mut::<28>().0;
            for (at, row) in slots.into_iter().flatten().zip(added) {
                rows[at] = row;
            }
            Le::put_at::<u32>(dbi, 28, size);
            return Ok(());
        }
    }
    // A kept entry at its new offset, if it moved.
    let shifted = |e: &[u8; 28]| -> Option<[u8; 28]> {
        let section = u16::from_le_bytes([e[0], e[1]]);
        let (_, list) = moved.iter().find(|m| m.0 == section)?;
        let offset = u32::from_le_bytes([e[4], e[5], e[6], e[7]]);
        let at = list.binary_search_by_key(&offset, |m| m.0).ok()?;
        let mut e = *e;
        Le::put_at::<u32>(&mut e, 4, list[at].1);
        Some(e)
    };
    // Millions of entries in a Debug link: each part of the old list is
    // sorted out in parallel, an entry of a replaced module dropped, a
    // moved one added again, and the rest kept, all in order.
    use rayon::prelude::*;
    type Part<'a> = (Vec<&'a [u8; 28]>, Vec<[u8; 28]>);
    let parts: Vec<Part<'_>> = (par.chunks(old.as_chunks::<28>().0, 1 << 14))
        .map(|chunk| {
            let (mut kept, mut moved) = (Vec::with_capacity(chunk.len()), Vec::new());
            for e in chunk {
                if replaced.contains(&usize::from(u16::from_le_bytes([e[16], e[17]]))) {
                    continue;
                }
                match shifted(e) {
                    Some(e) => moved.push(e),
                    None => kept.push(e),
                }
            }
            (kept, moved)
        })
        .collect();
    added.extend(parts.iter().flat_map(|(_, moved)| moved.iter().copied()));
    added.sort_by_key(key);
    let kept_len: usize = parts.iter().map(|(kept, _)| kept.len()).sum();
    // Copied whole: a splice would write the list a byte at a time.
    let size = (kept_len + added.len()) * 28;
    let mut out = Vec::with_capacity(dbi.len() - old.len() + size);
    out.extend_from_slice(&dbi[..module_end + 4]);
    // The kept entries are in order already, unless a writer sorted them
    // otherwise: merge the new ones in.
    let ends: Vec<_> = parts.iter().filter_map(|(kept, _)| Some((*kept.first()?, *kept.last()?))).collect();
    let mut parts = parts;
    if !(par.iter(&parts).all(|(kept, _)| kept.is_sorted_by_key(|e| key(e)))
        && ends.windows(2).all(|pair| key(pair[0].1) <= key(pair[1].0)))
    {
        let mut kept: Vec<&[u8; 28]> = parts.iter().flat_map(|(kept, _)| kept.iter().copied()).collect();
        kept.sort_by_key(|e| key(e));
        parts = vec![(kept, Vec::new())];
    }
    // A new entry goes before the first kept one of a greater key: each
    // part takes those below its last kept key, merged in parallel.
    let mut taken = Vec::with_capacity(parts.len());
    let mut from = 0;
    for (kept, _) in &parts {
        let to = kept.last().map_or(from, |last| from + added[from..].partition_point(|a| key(a) < key(last)));
        taken.push(from..to);
        from = to;
    }
    let start = out.len();
    out.resize(start + size, 0);
    let (mut rest, mut slots) = (&mut out[start..], Vec::with_capacity(parts.len()));
    for ((kept, _), range) in parts.iter().zip(&taken) {
        let (slot, tail) = rest.split_at_mut((kept.len() + range.len()) * 28);
        slots.push(slot);
        rest = tail;
    }
    rest.copy_from_slice(added[from..].as_flattened());
    (par.into_iter(slots).zip(&parts).zip(&taken))
        .for_each(|((slot, (kept, _)), range)| merge(slot, kept, &added[range.clone()]));
    out.extend_from_slice(&dbi[contribution_end..]);
    *dbi = out;
    let size = u32::try_from(size + 4).map_err(|e| int_context(e, "DBI contributions overflow"))?;
    Le::put_at::<u32>(dbi, 28, size);
    Ok(())
}

/// When an edit only changes sizes, flags or CRCs within existing slots,
/// the sorted merge can leave the other contributions in place. The sort
/// key includes the module, so equal keys never straddle a kept and a
/// replaced row. Match every replaced slot, including repeated keys.
fn matching_slots(
    par: &bald_par::Par,
    old: &[[u8; 28]],
    replaced: &FxHashSet<usize>,
    added: &[[u8; 28]],
) -> Option<Vec<Vec<usize>>> {
    use rayon::prelude::*;
    const PART: usize = 1 << 14;
    let slots: Vec<Vec<usize>> = par
        .chunks(old, PART)
        .enumerate()
        .map(|(i, part)| {
            // Include the predecessor to check order between chunks too.
            let start = i * PART;
            if !old[start.saturating_sub(1)..start + part.len()].is_sorted_by_key(contribution_key) {
                return None;
            }
            Some(
                part.iter()
                    .enumerate()
                    .filter_map(|(j, row)| {
                        let owner = usize::from(u16::from_le_bytes([row[16], row[17]]));
                        replaced.contains(&owner).then_some(start + j)
                    })
                    .collect(),
            )
        })
        .collect::<Option<_>>()?;
    let same = slots.iter().flatten().map(|&at| contribution_key(&old[at])).eq(added.iter().map(contribution_key));
    same.then_some(slots)
}

/// A DBI section contribution's sort key: section, offset, whether it is
/// sized, module, as `bald_pdb_sections::contributions` sorts them.
fn contribution_key(e: &[u8; 28]) -> (u16, u32, bool, u16) {
    (
        u16::from_le_bytes([e[0], e[1]]),
        u32::from_le_bytes([e[4], e[5], e[6], e[7]]),
        e[8..12] != [0; 4],
        u16::from_le_bytes([e[16], e[17]]),
    )
}

/// Write `kept` and `added`, both in key order, into `out`, each added
/// entry before the first kept one of a greater key.
fn merge(out: &mut [u8], kept: &[&[u8; 28]], added: &[[u8; 28]]) {
    let mut at = 0;
    merge_rows(kept, added, |entry| {
        out[at..at + 28].copy_from_slice(entry);
        at += 28;
    });
}

#[inline(always)]
fn merge_rows(kept: &[&[u8; 28]], added: &[[u8; 28]], mut put: impl FnMut(&[u8; 28])) {
    let mut next = added.iter().peekable();
    for &entry in kept {
        while let Some(new) = next.next_if(|new| contribution_key(new) < contribution_key(entry)) {
            put(new);
        }
        put(entry);
    }
    next.for_each(put);
}

/// `current` with `space`'s replacements applied. Records are deduplicated,
/// so a replacement may equal no other record: only records of a
/// replacement's length can, and those are compared in parallel. Unchanged
/// ranges are copied whole.
pub fn replace_records(
    par: &bald_par::Par,
    current: &types::Records,
    space: usize,
    replacements: &BTreeMap<(usize, usize), Vec<u8>>,
) -> Result<types::Records> {
    use rayon::prelude::*;
    let replaced: BTreeMap<usize, &[u8]> =
        replacements.range((space, 0)..(space + 1, 0)).map(|(&(_, i), bytes)| (i, bytes.as_slice())).collect();
    let values: FxHashSet<&[u8]> = replaced.values().copied().collect();
    ensure!(values.len() == replaced.len(), "type edit changes deduplication");
    let lengths: FxHashSet<usize> = values.iter().map(|v| v.len()).collect();
    let collides = par.into_iter(0..current.len()).any(|i| {
        let record = current.get(i).unwrap();
        lengths.contains(&record.len()) && collides_with(record, replaced.contains_key(&i), |r| values.contains(r))
    });
    ensure!(!collides, "type edit changes deduplication");
    let mut updated =
        types::Records { bytes: Vec::with_capacity(current.bytes.len()), offsets: Vec::with_capacity(current.len()) };
    let edits = replaced.iter().map(|(&i, &data)| (i, data));
    rewrite(current, edits, |bytes, kept| {
        if let Some((offsets, at)) = kept {
            updated.offsets.extend(rebased(offsets, at, updated.bytes.len()));
            updated.bytes.extend_from_slice(bytes);
            Ok(())
        } else {
            updated.checked_push(bytes)
        }
    })
    .map_err(anyhow::Error::msg)?;
    ensure!(updated.bytes.len() <= u32::MAX as usize, "PDB type stream exceeds 4 GiB");
    Ok(updated)
}
#[inline(always)]
fn collides_with(record: &[u8], replaced: bool, contains: impl FnOnce(&[u8]) -> bool) -> bool {
    !replaced && contains(record)
}
#[inline(always)]
fn rebased(offsets: &[u32], start: usize, new: usize) -> impl Iterator<Item = u32> {
    let delta = new as i64 - start as i64;
    offsets.iter().map(move |&o| (o as i64 + delta) as u32)
}
// A retained span carries its original offsets and byte origin. Each replacement is one record.
#[inline(always)]
fn rewrite<'a>(
    current: &types::Records,
    replaced: impl IntoIterator<Item = (usize, &'a [u8])>,
    mut emit: impl FnMut(&[u8], Option<(&[u32], usize)>) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    let header = current.offsets.first().map_or(current.bytes.len(), |&o| o as usize);
    emit(&current.bytes[..header], Some((&[], 0)))?;
    let mut next = 0;
    for (i, bytes) in replaced {
        if i >= current.len() {
            return Err("type replacement out of range");
        }
        if i > next {
            let start = current.offsets[next] as usize;
            emit(&current.bytes[start..current.offsets[i] as usize], Some((&current.offsets[next..i], start)))?;
        }
        emit(bytes, None)?;
        next = i + 1;
    }
    if next < current.len() {
        let start = current.offsets[next] as usize;
        emit(&current.bytes[start..], Some((&current.offsets[next..], start)))?;
    }
    Ok(())
}

/// The names stream's strings by offset.
pub fn name_ids(bytes: &[u8]) -> Result<FxHashMap<&str, u32>> {
    ensure!(types::u32_at(bytes, 0)? == 0xeffe_effe && types::u32_at(bytes, 4)? == 1, "unsupported names stream");
    let len = types::u32_at(bytes, 8)? as usize;
    let names = bytes.get(12..12 + len).context("truncated names")?;
    let mut out = FxHashMap::default();
    let mut at = 1;
    while at < names.len() {
        let end = types::cstring_end(names, at)?;
        out.insert(std::str::from_utf8(&names[at..end - 1])?, u32::try_from(at)?);
        at = end;
    }
    Ok(out)
}
/// The number of module records in the DBI stream.
pub fn module_count(dbi: &[u8]) -> Result<usize> {
    let end = 64 + types::u32_at(dbi, 24)? as usize;
    let (mut at, mut count) = (64, 0);
    while at < end {
        let a = types::cstring_end(dbi, at + 64)?;
        let b = types::cstring_end(dbi, a)?;
        at = (b + 3) & !3;
        count += 1;
    }
    Ok(count)
}
/// Whether the last module is lld-link's `* Linker *`, which stays last:
/// modules a patch adds go before it.
pub fn has_linker_module(dbi: &[u8]) -> Result<bool> {
    let count = module_count(dbi)?;
    if count == 0 {
        return Ok(false);
    }
    let at = module_record(dbi, count - 1)? + 64;
    let end = types::cstring_end(dbi, at)?;
    Ok(dbi.get(at..end - 1) == Some(bald_pdb_linker::NAME.as_bytes()))
}

pub fn module_record(dbi: &[u8], module: usize) -> Result<usize> {
    let mut at = 64;
    for _ in 0..module {
        let a = types::cstring_end(dbi, at + 64)?;
        let b = types::cstring_end(dbi, a)?;
        at = (b + 3) & !3;
    }
    Ok(at)
}

/// A re-placing patch's type state keeps a digest of a module's type
/// records in their place: it compares them, never reads them.
const DIGEST: &[u8; 2] = b"\xffD";

/// The digest form of a module's type records.
pub fn type_digest(raw: &[u8]) -> Vec<u8> {
    if is_digest(raw) {
        return raw.to_vec();
    }
    let mut out = DIGEST.to_vec();
    out.extend_from_slice(&twox_hash::XxHash3_128::oneshot(raw).to_le_bytes());
    out
}

fn is_digest(stored: &[u8]) -> bool {
    stored.len() == 18 && stored.starts_with(DIGEST)
}

/// Leave each full struct, class, union, interface or enum definition among
/// the TPI `superseded` (indices a re-placed module alone used, and uses no
/// more) a forward reference with no fields, in place, and rehash it in
/// `hashes`: a name lookup or forward reference then finds only the new
/// definition, as in a fresh PDB. Returns the byte ranges it changed.
pub fn retire_definitions(
    records: &mut types::Records,
    hashes: &mut [u8],
    superseded: &FxHashSet<u32>,
) -> Result<Vec<std::ops::Range<usize>>> {
    let mut changed = Vec::new();
    for &index in superseded {
        let ordinal = (index - types::FIRST) as usize;
        let record = records.get(ordinal).context("superseded type is missing")?;
        // Each kind's member count and properties, and its field list,
        // derivation list and vtable shape fields. MSVC's LF_CLASS2 family
        // has 32-bit properties ahead of the fields and the count after.
        let (count, property, fields): (usize, usize, &[usize]) = match types::u16_at(record, 2)? {
            0x1504 | 0x1505 | 0x1519 => (4, 6, &[8, 12, 16]),
            0x1608 | 0x1609 | 0x160b => (20, 4, &[8, 12, 16]),
            0x160a => (12, 4, &[8]),
            0x1506 => (4, 6, &[8]),
            0x1507 => (4, 6, &[12]),
            _ => continue,
        };
        let options = types::u16_at(record, property)?;
        if options & 0x80 != 0 {
            continue;
        }
        // The newer kinds' count is a numeric leaf: one of 0x8000 or more
        // is an integer leaf, which becomes the same leaf holding zero.
        let count_len = match types::u16_at(record, count)? {
            _ if count == 4 => 2,
            value if value < 0x8000 => 2,
            0x8000 => 3,
            0x8001 | 0x8002 => 4,
            0x8003 | 0x8004 => 6,
            0x8009 | 0x800a => 10,
            _ => continue,
        };
        let start = records.offsets[ordinal] as usize;
        let end = start + record.len();
        let bytes = &mut records.bytes[start..end];
        let value = if count_len == 2 { count } else { count + 2 };
        (bytes.get_mut(value..count + count_len)).context("a superseded type's member count is cut short")?.fill(0);
        Le::put_at::<u16>(bytes, property, options | 0x80);
        for &at in fields {
            bytes[at..at + 4].fill(0);
        }
        let hash = bald_codeview_type_stream::hash_value(bytes)?;
        hashes
            .get_mut(ordinal * 4..ordinal * 4 + 4)
            .context("type hash stream is short")?
            .copy_from_slice(&hash.to_le_bytes());
        changed.push(start..end);
    }
    changed.sort_unstable_by_key(|range| range.start);
    Ok(changed)
}

/// Leave each `LF_UDT_SRC_LINE`/`LF_UDT_MOD_SRC_LINE` among the IPI records
/// `old` (a re-placed module's, before `appended`) that names a type one
/// appended there names too naming no type, in place, rehashed in `hashes`:
/// where a type is declared then has only its new answer, as in a fresh
/// PDB. Returns the byte ranges it changed.
pub fn retire_source_lines(
    records: &mut types::Records,
    hashes: &mut [u8],
    old: &[u32],
    appended: std::ops::Range<usize>,
) -> Result<Vec<std::ops::Range<usize>>> {
    let udt = |record: &[u8]| -> Option<u32> {
        if !matches!(types::u16_at(record, 2).ok()?, 0x1606 | 0x1607) {
            return None;
        }
        Some(Le::read::<u32>(record, 4)?).filter(|&udt| udt != 0)
    };
    let named: FxHashSet<u32> = appended.clone().filter_map(|i| records.get(i).and_then(udt)).collect();
    let mut changed = Vec::new();
    if named.is_empty() {
        return Ok(changed);
    }
    for &index in old {
        let ordinal = (index - types::FIRST) as usize;
        if ordinal >= appended.start || !records.get(ordinal).and_then(udt).is_some_and(|u| named.contains(&u)) {
            continue;
        }
        let start = records.offsets[ordinal] as usize;
        let end = start + records.get(ordinal).context("a source line record is missing")?.len();
        records.bytes[start + 4..start + 8].fill(0);
        let hash = bald_codeview_type_stream::hash_value(&records.bytes[start..end])?;
        hashes
            .get_mut(ordinal * 4..ordinal * 4 + 4)
            .context("ID hash stream is short")?
            .copy_from_slice(&hash.to_le_bytes());
        changed.push(start..end);
    }
    changed.sort_unstable_by_key(|range| range.start);
    changed.dedup();
    Ok(changed)
}

/// Whether recorded type records (raw, or their digest) are `input`.
pub fn same_types(stored: &[u8], input: &[u8]) -> bool {
    if is_digest(stored) { stored == type_digest(input).as_slice() } else { stored == input }
}

/// Update retained contributions and the first contribution in the module header.
pub fn update_contributions(
    dbi: &mut [u8],
    rows: std::ops::Range<usize>,
    module: usize,
    at: usize,
    sizes: &[bald_pdb_model::Resize],
    data_crcs: &[bald_pdb_model::UpdateCrc],
) -> Result<()> {
    use types::{u16_at, u32_at};
    if sizes.is_empty() && data_crcs.is_empty() {
        return Ok(());
    }
    ensure!(dbi.get(at..).is_some_and(|header| header.len() >= 32), "truncated DBI module");
    ensure!(dbi.get(rows.clone()).is_some_and(|r| r.len().is_multiple_of(28)), "invalid DBI contributions");
    for &bald_pdb_model::Resize { at: bald_pdb_model::ContributionAt { section, offset }, old, new } in sizes {
        if old == new {
            continue;
        }
        // An empty section of the module may share the offset.
        let mut found = 0;
        for p in rows.clone().step_by(28) {
            if u16_at(dbi, p)? == section
                && u32_at(dbi, p + 4)? == offset
                && u16_at(dbi, p + 16)? as usize == module
                && u32_at(dbi, p + 8)? == old
            {
                Le::put_at::<u32>(dbi, p + 8, new);
                found += 1;
            }
        }
        ensure!(found == 1, "ambiguous or changed contribution");
        if u16_at(dbi, at + 4)? == section && u32_at(dbi, at + 8)? == offset && u32_at(dbi, at + 12)? == old {
            Le::put_at::<u32>(dbi, at + 12, new);
        }
    }
    for &bald_pdb_model::UpdateCrc { at: bald_pdb_model::ContributionAt { section, offset }, size, crc } in data_crcs {
        let same = |dbi: &[u8], p: usize| -> Result<bool> {
            Ok(u16_at(dbi, p)? == section && u32_at(dbi, p + 4)? == offset && u32_at(dbi, p + 8)? == size)
        };
        let mut found = 0;
        for p in rows.clone().step_by(28) {
            if same(dbi, p)? && u16_at(dbi, p + 16)? as usize == module {
                Le::put_at::<u32>(dbi, p + 20, crc);
                found += 1;
            }
        }
        ensure!(found == 1, "ambiguous or changed contribution");
        if same(dbi, at + 4)? {
            Le::put_at::<u32>(dbi, at + 24, crc);
        }
    }
    Ok(())
}
