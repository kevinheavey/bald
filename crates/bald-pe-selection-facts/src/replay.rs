//! Reading records back: each archive's record is read on first use and
//! kept for the link, and a member's plan borrows its names from the
//! member's bytes or the record's inline bytes.
use crate::{
    ALTERNATE_NAMES, ANTI_DEPENDENCIES, DEFINED, EXPORTS, INLINE, NO_DIRECTIVES, SEVERAL_DIRECTIVES, TABLE_SHIFT, file,
    header,
};
use bald_par::Mutex;
use bald_pe_extract_types::CachedArchive;
use bald_pe_symbol_plan::{RecordedMembers, RecordedPlan, SymbolPlan};
use std::borrow::Cow;
use std::path::{Path, PathBuf};

/// The records of one cache directory, for one link.
pub struct Recorded<'a> {
    directory: PathBuf,
    storage: &'a bald_input_storage::LinkStorage,
    /// Each archive's record, by slot; `None` for an archive without a
    /// record of its current identity.
    archives: Mutex<rustc_hash::FxHashMap<usize, Option<Archive<'a>>>>,
    /// The link's archives' slots by path, with how many paths they cover,
    /// and each archive's identity, once read.
    slots: Mutex<Slots>,
}

/// Slots by path, the paths they cover, and identities by slot.
type Slots = (usize, rustc_hash::FxHashMap<Vec<u8>, usize>, rustc_hash::FxHashMap<usize, Option<[u64; 3]>>);

struct Archive<'a> {
    bytes: &'a [u8],
    members: Vec<(u64, usize)>,
    /// The slot of each archive in the record's table, when that archive is
    /// in this link as the record knew it.
    table: Vec<Option<usize>>,
}

/// Fields read from a record's bytes, which a writer of this format made.
struct Reader<'b> {
    bytes: &'b [u8],
    at: usize,
}
impl<'b> Reader<'b> {
    fn take(&mut self, len: usize) -> Option<&'b [u8]> {
        let bytes = self.bytes.get(self.at..self.at.checked_add(len)?)?;
        self.at += len;
        Some(bytes)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.take(2)?.try_into().ok()?))
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn usize(&mut self) -> Option<usize> {
        usize::try_from(self.u32()?).ok()
    }
}

/// One member's fields, after its offset.
struct Member<'b> {
    flags: u8,
    drectve: Option<Option<(u32, u32, u32)>>,
    names: usize,
    entries: &'b [u8],
    inline: &'b [u8],
}

fn fields<'b>(reader: &mut Reader<'b>) -> Option<Member<'b>> {
    reader.u16()?; // The machine, which light parsing reads again.
    let flags = reader.u8()?;
    let drectve = match (reader.u32()?, reader.u32()?, reader.u32()?) {
        (NO_DIRECTIVES, ..) => Some(None),
        (SEVERAL_DIRECTIVES, ..) => None,
        one => Some(Some(one)),
    };
    let names = reader.usize()?;
    let weak = reader.usize()?;
    let entries = reader.take(names.checked_add(weak)?.checked_mul(16)?)?;
    let inline_len = reader.usize()?;
    let inline = reader.take(inline_len)?;
    Some(Member { flags, drectve, names, entries, inline })
}

/// The recorded facts a retry that selects archive members again replays,
/// when the link is one replay supports: lld-link mode without MinGW
/// auto-import, `--wrap`, a linker script or GNU roots. Links with LTO inputs
/// are refused where the walk sees them.
pub fn recorded<'a>(
    context: &bald_input_load::InputContext<'a>,
    request: &bald_pe_driver_types::LinkRequest<'_, '_>,
) -> Option<Box<dyn RecordedMembers<'a> + 'a>> {
    let options = request.options;
    let eligible = request.retry_archive_selection
        && options.lld_link
        && !request.ld_lld
        && !options.lld_mingw
        && !options.eager_auto_import()
        && request.wrap.is_empty()
        && request.script_sections.is_none()
        && request.undefined.is_empty();
    let cache = context.cache_read().cache_path().filter(|_| eligible)?;
    Some(Box::new(Recorded::new(cache, context.storage())))
}

impl<'a> Recorded<'a> {
    pub fn new(cache: &Path, storage: &'a bald_input_storage::LinkStorage) -> Self {
        Self { directory: crate::directory(cache), storage, archives: Default::default(), slots: Default::default() }
    }

    fn load(&self, paths: &[PathBuf], slot: usize) -> Option<Archive<'a>> {
        let (path, identity) = file(&self.directory, paths.get(slot)?)?;
        if header(&path)?.0 != identity {
            return None;
        }
        let bytes = self.storage.retain(bald_input_cache_io::read_regular(&path).ok()?).as_slice();
        let (recorded, count) = header(&path)?;
        // The file may have been rewritten since its header was read.
        if recorded != identity || bytes.get(..8)? != crate::MAGIC {
            return None;
        }
        let mut reader = Reader { bytes, at: 36 };
        let mut table = Vec::new();
        for _ in 0..reader.u32()? {
            let identity = [reader.u64()?, reader.u64()?, reader.u64()?];
            let len = reader.usize()?;
            table.push(self.slot(paths, reader.take(len)?, identity));
        }
        let mut members = Vec::with_capacity(count as usize);
        for _ in 0..count {
            let offset = reader.u64()?;
            members.push((offset, reader.at));
            fields(&mut reader)?;
        }
        (reader.at == bytes.len() && members.is_sorted_by_key(|&(offset, _)| offset)).then_some(Archive {
            bytes,
            members,
            table,
        })
    }

    /// The slot of the archive at `path` in this link, if it has `identity`.
    fn slot(&self, paths: &[PathBuf], path: &[u8], identity: [u64; 3]) -> Option<usize> {
        self.slots.with(|(covered, slots, identities)| {
            if *covered != paths.len() {
                *covered = paths.len();
                *slots = (paths.iter().enumerate())
                    .map(|(slot, path)| (path.as_os_str().as_encoded_bytes().to_vec(), slot))
                    .collect();
            }
            let slot = *slots.get(path)?;
            let current =
                identities.entry(slot).or_insert_with(|| file(&self.directory, &paths[slot]).map(|(_, id)| id));
            (*current == Some(identity)).then_some(slot)
        })
    }
}

/// A member's record: its archive record's bytes, where its fields start,
/// and the record's archive table as this link has it.
type MemberRecord<'a> = (&'a [u8], usize, Vec<Option<usize>>);

impl<'a> Recorded<'a> {
    /// The record of the member at `key`: its archive record's bytes, where
    /// its fields start, and the record's archive table as this link has it.
    fn member(&self, paths: &[PathBuf], (slot, offset): (usize, u64)) -> Option<MemberRecord<'a>> {
        self.archives.with(|archives| {
            let loaded = archives.entry(slot).or_insert_with(|| self.load(paths, slot)).as_ref()?;
            let at = loaded.members.binary_search_by_key(&offset, |&(offset, _)| offset).ok()?;
            Some((loaded.bytes, loaded.members[at].1, loaded.table.clone()))
        })
    }
}

impl<'a> RecordedMembers<'a> for Recorded<'a> {
    fn directives(&self, paths: &[PathBuf], key: (usize, u64)) -> Option<Option<(u32, u32, u32)>> {
        let (bytes, start, _) = self.member(paths, key)?;
        fields(&mut Reader { bytes, at: start })?.drectve
    }

    fn plan(&self, paths: &[PathBuf], key: (usize, u64), data: &'a [u8]) -> Option<RecordedPlan<'a>> {
        let (bytes, start, table) = self.member(paths, key)?;
        let fields = fields(&mut Reader { bytes, at: start })?;
        if fields.flags & ANTI_DEPENDENCIES != 0 {
            return None;
        }
        let mut names = Vec::with_capacity(fields.names);
        let mut defined = Vec::with_capacity(fields.names);
        let mut weak = Vec::new();
        let mut hints = Vec::with_capacity(fields.entries.len() / 16);
        for (index, entry) in fields.entries.as_chunks::<16>().0.iter().enumerate() {
            let mut entry = Reader { bytes: entry, at: 0 };
            let (position, len, flags, rank) = (entry.usize()?, entry.usize()?, entry.u32()?, entry.u32()?);
            let source = if flags & INLINE != 0 { fields.inline } else { data };
            let name = source.get(position..position.checked_add(len)?)?;
            let archive =
                (flags >> TABLE_SHIFT).checked_sub(1).and_then(|at| table.get(at as usize).copied().flatten());
            hints.push(archive.map(|slot| (slot, rank)));
            if index < fields.names {
                names.push(Cow::Borrowed(name));
                defined.push(flags & DEFINED != 0);
            } else {
                weak.push(name);
            }
        }
        let plan = SymbolPlan {
            names,
            defined,
            symbols: Vec::new(),
            weak_indices: Vec::new(),
            alternate_names: fields.flags & ALTERNATE_NAMES != 0,
            exports: fields.flags & EXPORTS != 0,
        };
        Some(RecordedPlan { plan, weak, hints })
    }
}

/// A replayed member: its light object (`CoffObject::parse_light`), its
/// plan, the IDs its record gave the plan's names, and its weak aliases'
/// names with theirs.
pub struct Prepared<'a> {
    pub object: bald_coff::CoffObject<'a>,
    pub plan: SymbolPlan<'a>,
    pub ids: Vec<Option<usize>>,
    pub weak: Vec<(&'a [u8], Option<usize>)>,
}

/// The link's archives and their paths, by slot.
pub type Link<'r, 'a> = (&'r rustc_hash::FxHashMap<usize, CachedArchive<'a>>, &'r [PathBuf]);

/// The member at `key` (archive slot, offset), prepared from its record;
/// `None` without `recorded` or a record of it. A hinted name takes the ID
/// of the index entry its hint names. With
/// `BALD_INTERNAL_TEST_PE_REPLAY_CHECK`, the plan is compared with the
/// member's own and each hint's entry with its name.
pub fn prepare<'a>(
    recorded: Option<&dyn RecordedMembers<'a>>,
    (archives, paths): Link<'_, 'a>,
    key: (usize, u64),
    name: String,
    bytes: &'a [u8],
) -> anyhow::Result<Option<Prepared<'a>>> {
    let Some(RecordedPlan { plan, weak, hints }) =
        recorded.filter(|_| bald_coff::is_coff(bytes)).and_then(|r| r.plan(paths, key, bytes))
    else {
        return Ok(None);
    };
    let entry = |hint: Option<(usize, u32)>| {
        let (slot, rank) = hint?;
        let archive = archives.get(&slot).filter(|archive| !archive.lazy_object)?;
        Some((archive.index.get(rank as usize)?.0, *archive.index_ids.get(rank as usize)?))
    };
    let entries: Vec<_> = hints.into_iter().map(entry).collect();
    let drectve = recorded.and_then(|recorded| recorded.directives(paths, key));
    if bald_env::pe_replay_check() {
        let full = bald_coff::CoffObject::parse(name.clone(), bytes)?;
        let expected = SymbolPlan::new(&full, false);
        let weak_names = (expected.weak_indices.iter())
            .map(|&index| full.symbol_name_at(bald_coff_types::SymbolId::from_usize_unchecked(index)));
        let mut hinted = plan.names.iter().map(|name| &**name).chain(weak.iter().copied()).zip(&entries);
        anyhow::ensure!(
            expected.names == plan.names
                && expected.defined == plan.defined
                && expected.alternate_names == plan.alternate_names
                && expected.exports == plan.exports
                && weak_names.eq(weak.iter().copied())
                && hinted.all(|(name, entry)| entry.is_none_or(|(indexed, _)| indexed == name)),
            "{name}: replayed selection facts differ from the member's"
        );
        if let Some(drectve) = drectve {
            let replayed = bald_coff::CoffObject::parse_replayed(name.clone(), bytes, drectve)?;
            anyhow::ensure!(
                replayed.header.machine == full.header.machine
                    && replayed.directives().eq(full.directives())
                    && replayed.raw_directives().eq(full.raw_directives()),
                "{name}: replayed directives differ from the member's"
            );
        }
    }
    let mut ids: Vec<Option<usize>> = entries.into_iter().map(|entry| entry.map(|(_, id)| id)).collect();
    let weak = weak.into_iter().zip(ids.split_off(plan.names.len().min(ids.len()))).collect();
    // Its one directive section, if any, as recorded: the section headers,
    // tens of thousands in a Debug object, are not read.
    let object = match drectve {
        Some(drectve) => bald_coff::CoffObject::parse_replayed(name, bytes, drectve)?,
        None => bald_coff::CoffObject::parse_light(name, bytes)?,
    };
    Ok(Some(Prepared { object, plan, ids, weak }))
}

/// A recorded member, prepared (see `prepare`), with its summary in `cache`:
/// its names interned now, in plan order, then its weak aliases', as a
/// parsed member's would be when the walk loads it. `key` is the member's
/// (archive slot, offset) and `name` its object name.
pub fn member<'a>(
    recorded: Option<&dyn RecordedMembers<'a>>,
    link: Link<'_, 'a>,
    (key, name): (bald_pe_extract_types::MemberKey, String),
    bytes: &'a [u8],
    names: &mut bald_pe_archive_names::ArchiveNames<'a>,
    cache: &mut bald_pe_extract_types::SymbolCache<'a>,
) -> anyhow::Result<Option<bald_coff::CoffObject<'a>>> {
    let Some(Prepared { object, plan, ids, weak }) = prepare(recorded, link, key.location(), name, bytes)? else {
        return Ok(None);
    };
    let ids: Vec<usize> = (plan.names.iter().enumerate())
        .map(|(index, name)| ids.get(index).copied().flatten().unwrap_or_else(|| names.intern(name)))
        .collect();
    let symbols = std::sync::Arc::new(bald_pe_extract_types::plan_symbols(plan, &ids));
    if !weak.is_empty() {
        let _ = symbols.weak_ids.set(weak.iter().map(|&(name, id)| id.unwrap_or_else(|| names.intern(name))).collect());
    }
    cache.insert(key.object_key(), symbols);
    Ok(Some(object))
}

/// Duplicates are found in symbols: parse the light objects among
/// `suspects`, the members the walk loaded for names a command-line object
/// defines, in full.
pub fn parse_suspects<'a>(
    suspects: Vec<((usize, u64), usize)>,
    force_multiple: bool,
    objects: &mut rustc_hash::FxHashMap<bald_pe_extract_types::ObjectKey, bald_pe_extract_types::ParsedCoff<'a>>,
) -> anyhow::Result<Vec<((usize, u64), usize)>> {
    // `/FORCE:MULTIPLE` accepts duplicates: there are none to find.
    let suspects = if force_multiple { Vec::new() } else { suspects };
    for (key, _) in &suspects {
        let Some(key) = bald_pe_extract_types::MemberKey::new(*key) else { continue };
        if let Some(object) = objects.get_mut(&key.object_key()).filter(|object| object.is_light()) {
            let mut full = bald_coff::CoffObject::parse(object.name.clone(), object.data)?;
            full.origin = object.origin;
            *object = std::sync::Arc::new(full);
        }
    }
    Ok(suspects)
}
