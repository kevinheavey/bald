//! Each archive member's archive-selection facts, recorded so that a PE
//! relink which must select archive members again can replay the selection
//! without parsing unchanged members (clanker-docs/pe-selection-replay-design.md).
//!
//! A record holds what lld-link mode's selection walk reads from a member:
//! its `SymbolPlan` (the names it defines and references, in order), the
//! names its weak externals alias, where its directives are, and its
//! machine. Names are not copied: each is an (offset, length) in the
//! member's bytes, which the unchanged archive still holds, and only names
//! that are not in those bytes are kept inline. A name that an archive's
//! symbol index holds also names that entry, so a replay can take its ID
//! from the index without hashing the name.
use bald_coff::CoffObject;
use bald_failure::Failure;
use bald_pe_extract_types::ExtractionCache;
use bald_pe_symbol_plan::SymbolPlan;
use rayon::prelude::*;
use std::path::{Path, PathBuf};

pub mod replay;

const MAGIC: &[u8; 8] = b"BPESEL04";
/// A member's directive section index: it has none, or several.
const NO_DIRECTIVES: u32 = u32::MAX;
const SEVERAL_DIRECTIVES: u32 = u32::MAX - 1;
/// An entry names a defined symbol.
const DEFINED: u32 = 1;
/// An entry's offset is into the member's inline bytes, not the member.
const INLINE: u32 = 2;
/// An entry's top bits: its hint's archive in the record's table, plus one.
const TABLE_SHIFT: u32 = 16;
/// The member has `/ALTERNATENAME` directives.
const ALTERNATE_NAMES: u8 = 1;
/// The member has export directives.
const EXPORTS: u8 = 2;
/// The member's weak auxiliary records are needed for alternate selection.
const ANTI_DEPENDENCIES: u8 = 4;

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
    bald_input_cache_io::open_regular::<false>(path).ok()?.read_exact(&mut bytes).ok()?;
    if &bytes[..8] != MAGIC {
        return None;
    }
    let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap_or_default());
    Some(([word(8), word(16), word(24)], u32::from_le_bytes(bytes[32..36].try_into().ok()?)))
}

/// What recording an lld-link mode link's archive members' facts needs of
/// its extraction, kept past it: the record serves only the next link's
/// replay, so it is written after the build is released. Each member is
/// known by the bytes it was parsed from; its parse is the link's.
pub struct Pending<'a> {
    directory: PathBuf,
    /// Per archive, its parsed members' offsets and bytes' addresses.
    members: rustc_hash::FxHashMap<usize, Vec<(u64, usize)>>,
    definers: Vec<Option<(usize, u64)>>,
    definer_ranks: Vec<u32>,
    /// Each (not lazily read) archive's index entries' name IDs.
    index_ids: rustc_hash::FxHashMap<usize, std::sync::Arc<Vec<usize>>>,
    symbols: bald_pe_extract_types::SymbolCache<'a>,
    paths: Vec<PathBuf>,
}

/// Take what `Pending::record` needs from an extraction that is done.
pub fn take<'a>(
    context: &bald_input_load::InputContext<'_>,
    (cache, paths): (&mut ExtractionCache<'a>, &[PathBuf]),
    lld_link: bool,
) -> Option<Pending<'a>> {
    // `--wrap` rewrites member bytes: names would not be in the archive.
    if !lld_link || cache.rewrite_member.is_some() {
        return None;
    }
    let directory = directory(context.cache_read().cache_path()?);
    let mut members: rustc_hash::FxHashMap<usize, Vec<(u64, usize)>> = Default::default();
    for (&key, object) in &cache.objects {
        let Some((slot, offset)) = key.member().map(|m| m.location()) else { continue };
        // A replayed member's light object has no symbols to record.
        if !object.is_light() && cache.archives.get(&slot).is_some_and(|a| !a.lazy_object) {
            members.entry(slot).or_default().push((offset, object.data.as_ptr() as usize));
        }
    }
    if members.is_empty() {
        return None;
    }
    let index_ids = (cache.archives.iter())
        .filter(|(_, archive)| !archive.lazy_object)
        .map(|(&slot, archive)| (slot, archive.index_ids.clone()))
        .collect();
    Some(Pending {
        directory,
        members,
        definers: std::mem::take(&mut cache.definers),
        definer_ranks: std::mem::take(&mut cache.definer_ranks),
        index_ids,
        symbols: std::mem::take(&mut cache.symbols),
        paths: paths.to_vec(),
    })
}

impl Pending<'_> {
    /// Record the facts of each archive member, as `objects` (the link's)
    /// parsed it, for each archive whose record is of another identity or
    /// holds fewer members.
    pub fn record(self, par: &bald_par::Par, objects: &[CoffObject<'_>]) {
        let parsed: rustc_hash::FxHashMap<usize, &CoffObject<'_>> =
            objects.iter().map(|object| (object.data.as_ptr() as usize, object)).collect();
        if std::fs::create_dir_all(&self.directory).is_err() {
            return;
        }
        let identities = (par.iter(&self.index_ids))
            .filter_map(|(&slot, _)| Some((slot, file(&self.directory, self.paths.get(slot)?)?.1)))
            .collect();
        let hints = Hints { pending: &self, identities };
        par.iter(&self.members).for_each(|(&slot, members)| {
            let Some((path, identity)) = self.paths.get(slot).and_then(|archive| file(&self.directory, archive)) else {
                return;
            };
            let mut members: Vec<(u64, &CoffObject<'_>)> =
                members.iter().filter_map(|(offset, data)| Some((*offset, *parsed.get(data)?))).collect();
            if header(&path).is_some_and(|(recorded, count)| recorded == identity && count as usize >= members.len()) {
                return;
            }
            members.sort_unstable_by_key(|&(offset, _)| offset);
            let _ = bald_atomic_write::replace(&path, &encode(identity, slot, &members, &hints));
        });
    }
}

/// Where the names of a link's archive members are in its archives' indexes.
struct Hints<'h, 'a> {
    pending: &'h Pending<'a>,
    /// Each archive's identity, as `file` reads it.
    identities: rustc_hash::FxHashMap<usize, [u64; 3]>,
}

impl Hints<'_, '_> {
    /// The archive and index position of the entry that defines name `id`.
    fn of(&self, id: usize) -> Option<(usize, u32)> {
        let (slot, _) = self.pending.definers.get(id).copied().flatten()?;
        let rank = *self.pending.definer_ranks.get(id)?;
        let indexed = self.pending.index_ids.get(&slot)?.get(rank as usize) == Some(&id);
        (indexed && self.identities.contains_key(&slot)).then_some((slot, rank))
    }

    /// The IDs of `plan`'s names then of its `weak` aliases' names, from the
    /// summary the link made of the member at `key`; empty without one.
    fn ids(&self, key: (usize, u64), plan: &SymbolPlan<'_>, weak: usize) -> Vec<Option<usize>> {
        let Some(summary) =
            bald_pe_extract_types::MemberKey::new(key).and_then(|m| self.pending.symbols.summary(m.object_key()))
        else {
            return Vec::new();
        };
        let defined = plan.defined.iter().filter(|&&defined| defined).count();
        if summary.defined.len() != defined || summary.undefined.len() != plan.names.len() - defined {
            return Vec::new();
        }
        let (mut defined, mut undefined) = (summary.defined.iter(), summary.undefined.iter());
        let names = plan.defined.iter().map(|&is| if is { defined.next() } else { undefined.next() }.copied());
        let aliases = summary.weak_ids.get().filter(|ids| ids.len() == weak);
        names.chain((0..weak).map(|index| aliases.map(|ids| ids[index]))).collect()
    }
}

/// The archives a record's hints name, in order; `at` maps a slot to its
/// position in `slots` plus one.
#[derive(Default)]
struct Table {
    slots: Vec<usize>,
    at: Vec<u16>,
}

impl Table {
    /// `slot`'s position plus one, adding it; `None` once the table is full.
    fn entry(&mut self, slot: usize) -> Option<u16> {
        if self.at.len() <= slot {
            self.at.resize(slot + 1, 0);
        }
        if self.at[slot] == 0 {
            let at = u16::try_from(self.slots.len() + 1).ok()?;
            self.slots.push(slot);
            self.at[slot] = at;
        }
        Some(self.at[slot])
    }
}

/// A record: its header, its table of the archives its hints name (identity
/// and path), then its members.
fn encode(identity: [u64; 3], slot: usize, members: &[(u64, &CoffObject<'_>)], hints: &Hints<'_, '_>) -> Vec<u8> {
    let mut table = Table::default();
    let mut body = Vec::new();
    let mut count = 0u32;
    for &(offset, object) in members {
        let start = body.len();
        if member(&mut body, (slot, offset), object, hints, &mut table).is_ok() {
            count += 1;
        } else {
            body.truncate(start);
        }
    }
    let mut out = MAGIC.to_vec();
    for word in identity {
        out.extend_from_slice(&word.to_le_bytes());
    }
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&(table.slots.len() as u32).to_le_bytes());
    for &slot in &table.slots {
        for word in hints.identities[&slot] {
            out.extend_from_slice(&word.to_le_bytes());
        }
        let path = hints.pending.paths[slot].as_os_str().as_encoded_bytes();
        out.extend_from_slice(&(path.len() as u32).to_le_bytes());
        out.extend_from_slice(path);
    }
    out.extend_from_slice(&body);
    out
}

/// One member: offset, machine, flags, directive section (index, offset,
/// size), then its plan's
/// entries, its weak aliases' entries and its inline name bytes. None if a
/// size does not fit the format; the member is then left out. Archives its
/// hints name join `table`.
fn member(
    out: &mut Vec<u8>,
    (slot, offset): (usize, u64),
    object: &CoffObject<'_>,
    hints: &Hints<'_, '_>,
    table: &mut Table,
) -> Result<(), Failure> {
    let plan = SymbolPlan::new(object, false);
    let anti_dependencies = plan.weak_indices.iter().any(|&index| {
        let symbol = bald_coff_types::SymbolId::from_usize_unchecked(index);
        object.weak_search(symbol) == Some(bald_coff_types::IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY)
    });
    let weak: Vec<&[u8]> = (plan.weak_indices.iter())
        .map(|&index| object.symbol_name_at(bald_coff_types::SymbolId::from_usize_unchecked(index)))
        .collect();
    let ids = hints.ids((slot, offset), &plan, weak.len());
    // Where the directive section's bytes are, as a parse reads them, so a
    // replay need not read the section headers to find it.
    let mut drectves = (object.sections.iter().enumerate())
        .filter(|&(index, _)| object.section_name_at(index) == b".drectve")
        .map(|(index, section)| {
            let bytes = object.section_data(section);
            let at = if bytes.is_empty() { 0 } else { bytes.as_ptr() as usize - object.data.as_ptr() as usize };
            Some((u32::try_from(index).ok()?, u32::try_from(at).ok()?, u32::try_from(bytes.len()).ok()?))
        });
    let drectve = match (drectves.next(), drectves.next()) {
        (None, _) => (NO_DIRECTIVES, 0, 0),
        (Some(Some(one)), None) if one.0 < SEVERAL_DIRECTIVES => one,
        _ => (SEVERAL_DIRECTIVES, 0, 0),
    };
    let flags = if plan.alternate_names { ALTERNATE_NAMES } else { 0 }
        | if plan.exports { EXPORTS } else { 0 }
        | if anti_dependencies { ANTI_DEPENDENCIES } else { 0 };
    out.extend_from_slice(&offset.to_le_bytes());
    out.extend_from_slice(&object.header.machine.to_le_bytes());
    out.push(flags);
    out.extend_from_slice(&drectve.0.to_le_bytes());
    out.extend_from_slice(&drectve.1.to_le_bytes());
    out.extend_from_slice(&drectve.2.to_le_bytes());
    out.extend_from_slice(&u32::try_from(plan.names.len()).map_err(|_| Failure::DoesNotFit)?.to_le_bytes());
    out.extend_from_slice(&u32::try_from(weak.len()).map_err(|_| Failure::DoesNotFit)?.to_le_bytes());
    let base = object.data.as_ptr() as usize;
    let end = base + object.data.len();
    let mut inline = Vec::new();
    let mut entry = |out: &mut Vec<u8>, name: &[u8], flags: u32, id: Option<usize>| -> Result<(), Failure> {
        let at = name.as_ptr() as usize;
        let (position, mut flags) = if at >= base && at + name.len() <= end {
            (at - base, flags)
        } else {
            inline.extend_from_slice(name);
            (inline.len() - name.len(), flags | INLINE)
        };
        let mut rank = 0;
        if let Some((hinted, at)) = id.and_then(|id| hints.of(id))
            && let Some(index) = table.entry(hinted)
        {
            (flags, rank) = (flags | u32::from(index) << TABLE_SHIFT, at);
        }
        out.extend_from_slice(&u32::try_from(position).map_err(|_| Failure::DoesNotFit)?.to_le_bytes());
        out.extend_from_slice(&u32::try_from(name.len()).map_err(|_| Failure::DoesNotFit)?.to_le_bytes());
        out.extend_from_slice(&flags.to_le_bytes());
        out.extend_from_slice(&rank.to_le_bytes());
        Ok(())
    };
    let id = |index: usize| ids.get(index).copied().flatten();
    for (index, (name, &defined)) in plan.names.iter().zip(&plan.defined).enumerate() {
        entry(out, name, if defined { DEFINED } else { 0 }, id(index))?;
    }
    for (index, name) in weak.into_iter().enumerate() {
        entry(out, name, 0, id(plan.names.len() + index))?;
    }
    out.extend_from_slice(&u32::try_from(inline.len()).map_err(|_| Failure::DoesNotFit)?.to_le_bytes());
    out.extend_from_slice(&inline);
    Ok(())
}
