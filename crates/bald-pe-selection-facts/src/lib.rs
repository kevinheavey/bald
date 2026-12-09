//! Each archive member's archive-selection facts, recorded so that a PE
//! relink which must select archive members again can replay the selection
//! without parsing unchanged members (clanker-docs/pe-selection-replay-design.md).
//!
//! A record holds what lld-link mode's selection walk reads from a member:
//! its `SymbolPlan` (the names it defines and references, in order), the
//! names its weak externals alias, where its directives are, and its
//! machine. Names are not copied: each is an (offset, length) in the
//! member's bytes, which the unchanged archive still holds, and only names
//! that are not in those bytes are kept inline.
use bald_coff::CoffObject;
use bald_pe_extract_types::ExtractionCache;
use bald_pe_symbol_plan::SymbolPlan;
use rayon::prelude::*;
use std::path::{Path, PathBuf};

pub mod replay;

const MAGIC: &[u8; 8] = b"BPESEL01";
/// An entry names a defined symbol.
const DEFINED: u32 = 1;
/// An entry's offset is into the member's inline bytes, not the member.
const INLINE: u32 = 2;
/// The member has `/ALTERNATENAME` directives.
const ALTERNATE_NAMES: u8 = 1;
/// The member has export directives.
const EXPORTS: u8 = 2;

/// The directory of `cache`'s records.
pub fn directory(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".pe-selection")
}

/// An archive's record path, one per archive path, and its current identity
/// (size, modification time, change stamp), which the record must hold.
pub fn file(directory: &Path, archive: &Path) -> Option<(PathBuf, [u64; 3])> {
    let (size, time) = bald_input_name::path_note_time(archive)?;
    let identity = [size, time.mtime_ns, u64::from(time.stamp)];
    let key = bald_input_fingerprint::probe_hash(archive.as_os_str().as_encoded_bytes());
    Some((directory.join(format!("{key:016x}")), identity))
}

/// A record's identity and member count, from its header.
pub fn header(path: &Path) -> Option<([u64; 3], u32)> {
    use std::io::Read;
    let mut bytes = [0u8; 36];
    std::fs::File::open(path).ok()?.read_exact(&mut bytes).ok()?;
    if &bytes[..8] != MAGIC {
        return None;
    }
    let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap_or_default());
    Some(([word(8), word(16), word(24)], u32::from_le_bytes(bytes[32..36].try_into().ok()?)))
}

/// Record the facts of every archive member this lld-link mode link parsed,
/// for each archive whose record is of another identity or holds fewer members.
pub fn record(
    context: &bald_input_load::InputContext<'_>,
    (cache, paths): (&ExtractionCache<'_>, &[PathBuf]),
    lld_link: bool,
    timer: &mut bald_timing::Timer,
) {
    // `--wrap` rewrites member bytes: names would not be in the archive.
    if !lld_link || cache.rewrite_member.is_some() {
        return;
    }
    let Some(base) = context.cache_read().cache_path() else {
        return;
    };
    let directory = directory(base);
    let mut archives: rustc_hash::FxHashMap<usize, Vec<(u64, &CoffObject<'_>)>> = Default::default();
    for (&(slot, offset), object) in &cache.objects {
        // A replayed member's light object has no symbols to record.
        if offset != u64::MAX && !object.is_light() && cache.archives.get(&slot).is_some_and(|a| !a.lazy_object) {
            archives.entry(slot).or_default().push((offset, object));
        }
    }
    if archives.is_empty() || std::fs::create_dir_all(&directory).is_err() {
        return;
    }
    archives.into_par_iter().for_each(|(slot, mut members)| {
        let Some((path, identity)) = paths.get(slot).and_then(|archive| file(&directory, archive)) else {
            return;
        };
        if header(&path).is_some_and(|(recorded, count)| recorded == identity && count as usize >= members.len()) {
            return;
        }
        members.sort_unstable_by_key(|&(offset, _)| offset);
        let _ = bald_atomic_write::replace(&path, &encode(identity, &members));
    });
    timer.phase("pe-selection-facts");
}

fn encode(identity: [u64; 3], members: &[(u64, &CoffObject<'_>)]) -> Vec<u8> {
    let mut out = MAGIC.to_vec();
    for word in identity {
        out.extend_from_slice(&word.to_le_bytes());
    }
    let counted = out.len();
    out.extend_from_slice(&0u32.to_le_bytes());
    let mut count = 0u32;
    for &(offset, object) in members {
        let start = out.len();
        if member(&mut out, offset, object).is_some() {
            count += 1;
        } else {
            out.truncate(start);
        }
    }
    out[counted..counted + 4].copy_from_slice(&count.to_le_bytes());
    out
}

/// One member: offset, machine, flags, directive range, then its plan's
/// entries, its weak aliases' entries and its inline name bytes. None if a
/// size does not fit the format; the member is then left out.
fn member(out: &mut Vec<u8>, offset: u64, object: &CoffObject<'_>) -> Option<()> {
    let plan = SymbolPlan::new(object, false);
    let weak: Vec<&[u8]> = (plan.weak_indices.iter())
        .map(|&index| object.symbol_name_at(bald_coff_types::SymbolId::from_usize_unchecked(index)))
        .collect();
    let drectve = (object.sections.iter().enumerate())
        .find(|&(index, _)| object.section_name_at(index) == b".drectve")
        .map_or((0, 0), |(_, section)| (section.pointer_to_raw_data, section.size_of_raw_data));
    let flags = if plan.alternate_names { ALTERNATE_NAMES } else { 0 } | if plan.exports { EXPORTS } else { 0 };
    out.extend_from_slice(&offset.to_le_bytes());
    out.extend_from_slice(&object.header.machine.to_le_bytes());
    out.push(flags);
    out.extend_from_slice(&drectve.0.to_le_bytes());
    out.extend_from_slice(&drectve.1.to_le_bytes());
    out.extend_from_slice(&u32::try_from(plan.names.len()).ok()?.to_le_bytes());
    out.extend_from_slice(&u32::try_from(weak.len()).ok()?.to_le_bytes());
    let base = object.data.as_ptr() as usize;
    let end = base + object.data.len();
    let mut inline = Vec::new();
    let mut entry = |out: &mut Vec<u8>, name: &[u8], flags: u32| -> Option<()> {
        let at = name.as_ptr() as usize;
        let (position, flags) = if at >= base && at + name.len() <= end {
            (at - base, flags)
        } else {
            inline.extend_from_slice(name);
            (inline.len() - name.len(), flags | INLINE)
        };
        out.extend_from_slice(&u32::try_from(position).ok()?.to_le_bytes());
        out.extend_from_slice(&u32::try_from(name.len()).ok()?.to_le_bytes());
        out.extend_from_slice(&flags.to_le_bytes());
        Some(())
    };
    for (name, &defined) in plan.names.iter().zip(&plan.defined) {
        entry(out, name, if defined { DEFINED } else { 0 })?;
    }
    for name in weak {
        entry(out, name, 0)?;
    }
    out.extend_from_slice(&u32::try_from(inline.len()).ok()?.to_le_bytes());
    out.extend_from_slice(&inline);
    Some(())
}
