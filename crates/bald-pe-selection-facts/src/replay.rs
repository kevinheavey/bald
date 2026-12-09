//! Reading records back: each archive's record is read on first use and
//! kept for the link, and a member's plan borrows its names from the
//! member's bytes or the record's inline bytes.
use crate::{ALTERNATE_NAMES, DEFINED, EXPORTS, INLINE, file, header};
use bald_pe_symbol_plan::{RecordedMembers, SymbolPlan};
use std::borrow::Cow;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

/// The records of one cache directory, for one link.
pub struct Recorded<'a> {
    directory: PathBuf,
    storage: &'a bald_input_storage::LinkStorage,
    /// Each archive's record and its members' (offset, start) in it; `None`
    /// for an archive without a record of its current identity.
    archives: Mutex<rustc_hash::FxHashMap<PathBuf, Option<Archive<'a>>>>,
}

struct Archive<'a> {
    bytes: &'a [u8],
    members: Vec<(u64, usize)>,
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
    names: usize,
    entries: &'b [u8],
    inline: &'b [u8],
}

fn fields<'b>(reader: &mut Reader<'b>) -> Option<Member<'b>> {
    reader.u16()?; // The machine, which light parsing reads again.
    let flags = reader.u8()?;
    reader.u32()?; // The directives' location, which light parsing reads again.
    reader.u32()?;
    let names = reader.usize()?;
    let weak = reader.usize()?;
    let entries = reader.take(names.checked_add(weak)?.checked_mul(12)?)?;
    let inline_len = reader.usize()?;
    let inline = reader.take(inline_len)?;
    Some(Member { flags, names, entries, inline })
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
        && !options.auto_import
        && request.wrap.is_empty()
        && request.script_sections.is_none()
        && request.undefined.is_empty();
    let cache = context.cache_read().cache_path().filter(|_| eligible)?;
    Some(Box::new(Recorded::new(cache, context.storage())))
}

impl<'a> Recorded<'a> {
    pub fn new(cache: &Path, storage: &'a bald_input_storage::LinkStorage) -> Self {
        Self { directory: crate::directory(cache), storage, archives: Default::default() }
    }

    fn load(&self, archive: &Path) -> Option<Archive<'a>> {
        let (path, identity) = file(&self.directory, archive)?;
        if header(&path)?.0 != identity {
            return None;
        }
        let bytes = self.storage.retain(std::fs::read(&path).ok()?).as_slice();
        let (recorded, count) = header(&path)?;
        // The file may have been rewritten since its header was read.
        if recorded != identity || bytes.get(..8)? != crate::MAGIC {
            return None;
        }
        let mut reader = Reader { bytes, at: 36 };
        let mut members = Vec::with_capacity(count as usize);
        for _ in 0..count {
            let offset = reader.u64()?;
            members.push((offset, reader.at));
            fields(&mut reader)?;
        }
        (reader.at == bytes.len() && members.is_sorted_by_key(|&(offset, _)| offset))
            .then_some(Archive { bytes, members })
    }
}

impl<'a> RecordedMembers<'a> for Recorded<'a> {
    fn recorded(&self, archive: &Path, offset: u64) -> bool {
        let mut archives = self.archives.lock().unwrap_or_else(|e| e.into_inner());
        let loaded = archives.entry(archive.to_owned()).or_insert_with(|| self.load(archive));
        loaded
            .as_ref()
            .is_some_and(|loaded| loaded.members.binary_search_by_key(&offset, |&(offset, _)| offset).is_ok())
    }

    fn plan(&self, archive: &Path, offset: u64, data: &'a [u8]) -> Option<(SymbolPlan<'a>, Vec<&'a [u8]>)> {
        let (bytes, start) = {
            let mut archives = self.archives.lock().unwrap_or_else(|e| e.into_inner());
            let loaded = archives.entry(archive.to_owned()).or_insert_with(|| self.load(archive)).as_ref()?;
            let at = loaded.members.binary_search_by_key(&offset, |&(offset, _)| offset).ok()?;
            (loaded.bytes, loaded.members[at].1)
        };
        let fields = fields(&mut Reader { bytes, at: start })?;
        let mut names = Vec::with_capacity(fields.names);
        let mut defined = Vec::with_capacity(fields.names);
        let mut weak = Vec::new();
        for (index, entry) in fields.entries.as_chunks::<12>().0.iter().enumerate() {
            let mut entry = Reader { bytes: entry, at: 0 };
            let (position, len, flags) = (entry.usize()?, entry.usize()?, entry.u32()?);
            let source = if flags & INLINE != 0 { fields.inline } else { data };
            let name = source.get(position..position.checked_add(len)?)?;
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
            weak_indices: Vec::new(),
            alternate_names: fields.flags & ALTERNATE_NAMES != 0,
            exports: fields.flags & EXPORTS != 0,
        };
        Some((plan, weak))
    }
}

/// A recorded member, light (`CoffObject::parse_light`), its plan and its
/// weak aliases' names; `None` without `recorded` or a record of it. With
/// `BALD_INTERNAL_TEST_PE_REPLAY_CHECK`, the plan is compared with the
/// member's own. `at` is the member's archive and offset.
pub fn prepare<'a>(
    recorded: Option<&dyn RecordedMembers<'a>>,
    (archive, offset): (&Path, u64),
    name: String,
    bytes: &'a [u8],
) -> anyhow::Result<Option<Prepared<'a>>> {
    let Some((plan, weak)) =
        recorded.filter(|_| bald_coff::is_coff(bytes)).and_then(|r| r.plan(archive, offset, bytes))
    else {
        return Ok(None);
    };
    if bald_env::pe_replay_check() {
        let full = bald_coff::CoffObject::parse(name.clone(), bytes)?;
        let expected = SymbolPlan::new(&full, false);
        let weak_names = (expected.weak_indices.iter())
            .map(|&index| full.symbol_name_at(bald_coff_types::SymbolId::from_usize_unchecked(index)));
        anyhow::ensure!(
            expected.names == plan.names
                && expected.defined == plan.defined
                && expected.alternate_names == plan.alternate_names
                && expected.exports == plan.exports
                && weak_names.eq(weak.iter().copied()),
            "{name}: replayed selection facts differ from the member's"
        );
    }
    Ok(Some((bald_coff::CoffObject::parse_light(name, bytes)?, plan, weak)))
}

/// A replayed member's light object, plan and weak aliases' names.
pub type Prepared<'a> = (bald_coff::CoffObject<'a>, SymbolPlan<'a>, Vec<&'a [u8]>);

/// A recorded member, prepared (see `prepare`), with its summary in `cache`:
/// its names interned now, in plan order, then its weak aliases', as a
/// parsed member's would be when the walk loads it. `key` is the member's
/// archive, its (archive slot, offset) and its object name.
pub fn member<'a>(
    recorded: Option<&dyn RecordedMembers<'a>>,
    (archive, key, name): (&Path, (usize, u64), String),
    bytes: &'a [u8],
    names: &mut bald_pe_extract_types::names::ArchiveNames<'a>,
    cache: &mut bald_pe_extract_types::SymbolCache<'a>,
) -> anyhow::Result<Option<bald_coff::CoffObject<'a>>> {
    let Some((object, plan, weak)) = prepare(recorded, (archive, key.1), name, bytes)? else {
        return Ok(None);
    };
    let ids = names.intern_all(plan.names.clone());
    let symbols = std::sync::Arc::new(bald_pe_extract_types::plan_symbols(plan, ids));
    if !weak.is_empty() {
        let _ = symbols.weak_ids.set(weak.iter().map(|name| names.intern(name)).collect());
    }
    cache.insert(key, symbols);
    Ok(Some(object))
}

/// Duplicates are found in symbols: parse the light objects among
/// `suspects`, the members the walk loaded for names a command-line object
/// defines, in full.
pub fn parse_suspects<'a>(
    suspects: Vec<((usize, u64), usize)>,
    force_multiple: bool,
    objects: &mut rustc_hash::FxHashMap<(usize, u64), bald_pe_extract_types::ParsedCoff<'a>>,
) -> anyhow::Result<Vec<((usize, u64), usize)>> {
    // `/FORCE:MULTIPLE` accepts duplicates: there are none to find.
    let suspects = if force_multiple { Vec::new() } else { suspects };
    for (key, _) in &suspects {
        if let Some(object) = objects.get_mut(key).filter(|object| object.is_light()) {
            let mut full = bald_coff::CoffObject::parse(object.name.clone(), object.data)?;
            full.origin = object.origin;
            *object = std::sync::Arc::new(full);
        }
    }
    Ok(suspects)
}
