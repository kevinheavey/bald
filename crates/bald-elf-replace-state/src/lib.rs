//! What a re-placing patch leaves for the next one (`<cache>.elf-replace`):
//! its segments, the tables it moved, and where each object it re-placed is.
pub mod calls;
use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state_words::{Array, Reader, Writer};
use bald_failure::Failure;

/// A table a patch moved to the end of the file, with room to grow.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Region {
    pub name: Vec<u8>,
    pub offset: u64,
    pub size: u64,
    pub capacity: u64,
    /// Where the section was in the full link's file, and its size there:
    /// the cache's placements index that copy.
    pub origin: u64,
    pub origin_size: u64,
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EntryAddress(pub u64);
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BodyAddress(pub u64);
/// A name an object defines, its address and the room there.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Name {
    pub name: Vec<u8>,
    pub address: EntryAddress,
    pub room: u64,
    pub function: bool,
    pub weak: bool,
    /// The definition's visibility (`st_other & 3`).
    pub visibility: u8,
    /// Its address is other sections' too (identical code folding).
    pub shared: bool,
    /// Where `.symtab` names it: the body of a function a patch moved,
    /// whose `address` then holds a jump there.
    pub body: BodyAddress,
}

/// An object a patch re-placed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Object {
    /// Its cache key, with a codegen unit's session name dropped.
    pub key: String,
    /// A hash of its bytes as placed.
    pub hash: u64,
    /// Its loaded sections: address, size, executable.
    pub ranges: Vec<(u64, u64, bool)>,
    pub tls: Vec<(u64, u64)>,
    pub locals: Vec<Vec<u8>>,
    /// Those of its local symbols that none of its ranges hold, by name and
    /// address: what an empty section names, or the end of one.
    pub outside: Vec<(Vec<u8>, u64)>,
    pub names: Vec<Name>,
    /// Undefined names in this placed revision, for archive selection checks.
    pub undefined: Vec<Vec<u8>>,
    /// The subset of undefined names that did not demand archive extraction.
    pub weak_undefined: Vec<Vec<u8>>,
    /// The global names its sections a patch laid out refer to, of those a
    /// full link would keep too, where the link collects unused sections:
    /// for an object patches only added sections to, those of the added.
    pub used: Vec<Vec<u8>>,
    /// The global names it defines in sections no patch laid out: another
    /// object's copy of each is the image's (an inline function's).
    pub spare: Vec<Vec<u8>>,
    /// Those of `spare` it has first in the link's order: the same as the image's.
    pub ahead: Vec<Vec<u8>>,
    /// The keys of the objects whose copies those are.
    pub behind: Vec<Vec<u8>>,
    /// Distinct global call targets, keyed by this cache's name identities.
    pub gnu_calls: Option<Box<Vec<(u32, u64, u64)>>>,
    /// The first `.symtab` entry of its local symbols in the full link's
    /// table, which tells it in that link's records; `u32::MAX` if none.
    pub owner: u32,
    /// A later patch made a file use a name that none of its files used before. A function of this one that `used` leaves out
    /// can be in use since.
    pub outdated: bool,
    /// Its debug contributions: section, offset in it, size.
    pub debug: Vec<(Vec<u8>, u64, u64)>,
    /// For an object no relink changed, which patches only added sections
    /// to: where each of its sections the image has is (index, address).
    pub present: Option<Vec<(u64, u64)>>,
    /// A hash of its thread-local sections' types, sizes and alignments
    /// (`bald_input_fingerprint::tls_shape`): what it adds to the block each
    /// thread gets.
    pub tls_shape: u64,
    /// A hash of its accesses to thread-locals through the loader
    /// (`bald_elf_replace_tls::uses`): the slots a shared library's link
    /// made for it. 0 where nothing told them.
    pub tls_uses: u64,
    /// The accesses themselves (`bald_elf_replace_tls::used`): which of
    /// them are by a name the loader binds is the image's to say.
    pub tls_read: Vec<(u8, (u32, u64, u64))>,
    /// A hash of its loaded note sections (`bald_input_fingerprint::notes`).
    pub notes: u64,
    /// For an object a patch laid out again: what an edit that only
    /// changes bytes of its code and data leaves the same
    /// (`bald_elf_replace_quiet::signature`; 0 if it has none), and where
    /// each of its sections such an edit rewrites is (index, address).
    pub quiet: u64,
    pub placed: Vec<(u32, u64)>,
}

impl Object {
    /// Where the image has the sections of the object, by their indexes.
    pub fn places(&self) -> impl Iterator<Item = (usize, u64)> {
        let placed = self.placed.iter().filter(|_| self.present.is_none());
        let present = self.present.iter().flatten().map(|&(section, at)| (section as usize, at));
        present.chain(placed.map(|&(section, at)| (section as usize, at)))
    }
}

/// Retain reference order and the weak subset in one input-symbol walk.
pub fn undefined_names<'a>(names: impl Iterator<Item = (&'a [u8], bool)>) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let (mut all, mut weak) = (Vec::new(), Vec::new());
    for (name, is_weak) in names {
        all.push(name.to_vec());
        if is_weak {
            weak.push(name.to_vec());
        }
    }
    (all, weak)
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    /// The cache generation of the full link the image came from.
    pub generation: [u8; 16],
    /// The patched output's size: a state for another output is not used.
    pub output_size: u64,
    pub code: Area,
    pub rodata: Area,
    pub data: Area,
    /// Room the full link left inside the range the loader makes read-only
    /// after relocation, for what a patch must keep so: none (no capacity)
    /// where the link left none.
    pub relro: Area,
    /// The moved `.eh_frame`, `.eh_frame_hdr` and `.rela.dyn`, in `rodata`.
    pub eh_frame: Area,
    pub eh_frame_hdr: Area,
    pub rela_dyn: Area,
    /// `.relr.dyn`, the packed relative relocations: where the link left
    /// room after it, or moved to `rodata`; no capacity where none is.
    pub relr: Area,
    /// `.init_array` and `.fini_array`.
    pub arrays: [Array; 2],
    /// Room in `rodata` for `.dynsym`, `.dynstr`, `.gnu.hash`,
    /// `.gnu.version` and `.gnu.version_r`, each of which moves there
    /// (`used` is then not zero) once a patch changes it: what the image
    /// exports and imports, and the symbol versions it requires.
    pub dynamic: [Area; 5],
    /// Non-loaded tables moved to the end of the file.
    pub regions: Vec<Region>,
    /// The full link's `.symtab` (offset, size, first global) and `.strtab`
    /// (offset, size), still in the file: the cache's symbol slots of the
    /// objects no patch re-placed index it.
    pub original_symbols: [u64; 5],
    /// The offset in the moved `.debug_abbrev` of the table emptied units
    /// use, once a patch added it.
    pub empty_abbreviations: Option<u64>,
    /// No object the image holds uses one of the image's bound symbols
    /// (`_end`, `_edata` and the like), as of the patch that left this
    /// state: the next one need not read every input's symbols to tell.
    pub bounds_unused: bool,
    /// The imports patches added that the image still has. Each is bound
    /// through a slot of the patch's own, with no entry in the image's
    /// procedure linkage table: a later patch can take it out again.
    pub imports: Vec<Vec<u8>>,
    /// A prior patch let a pinned definition cross object ownership.
    pub shared_ownership: bool,
    pub objects: Vec<Object>,
    /// Archive members a patch found to hold the bytes the image has, by
    /// key, with a hash of those bytes: rustc rewrites an rlib whole.
    /// Shared: a state is cloned for each attempt at a patch, and a large
    /// build's (74,000 entries) took 7 ms to copy.
    pub unchanged: std::sync::Arc<Vec<(String, u64)>>,
    /// Complete membership after a patch that changed archive selection.
    pub selected_members: Option<Vec<String>>,
}

/// Identifies the state staged alongside an output, which the input cache
/// records: an image whose state goes missing is linked in full, not patched
/// by the full link's records. Optional state can fail to publish.
#[derive(Clone, Copy)]
pub struct Saved {
    pub revision: Option<std::num::NonZeroU128>,
}

/// What an image whose state could not be published records: no state's.
pub const UNPUBLISHED: Saved = Saved { revision: Some(std::num::NonZeroU128::MAX) };

/// A state being read ([`State::fetch_for_image`]).
pub struct Fetching(bald_par::Mutex<Option<Wait>>, bool);
type Wait = Box<dyn FnOnce() -> Result<Option<State>, String> + Send>;
impl Fetching {
    /// A small state can be read and rewritten within a single worker.
    pub fn small(&self) -> bool {
        self.1
    }
    pub fn take(&self) -> Result<Option<State>, String> {
        let read = self.0.with(Option::take);
        read.ok_or("the re-placement state was taken already")?()
    }
}
impl State {
    /// Donated slots can overlap the donor's or receiver's section records.
    /// Only that rare history needs an unchanged-owner range proof; ordinary
    /// patches neither collect nor sort the prior objects' storage.
    /// `changed` tells the changed objects' keys, `replaced` the (start,
    /// size) ranges they leave.
    pub fn overlaps(
        &self,
        changed: impl Fn(&str) -> bool,
        replaced: impl Iterator<Item = (u64, u64)>,
    ) -> Result<(), String> {
        if !self.shared_ownership {
            return Ok(());
        }
        let mut kept: Vec<(u64, u64)> = (self.objects.iter())
            .filter(|object| !changed(object.key.as_str()))
            .flat_map(|object| object.ranges.iter())
            .filter(|&&(_, size, _)| size != 0)
            .map(|&(start, size, _)| (start, start.saturating_add(size)))
            .collect();
        kept.sort_unstable();
        let mut end = 0;
        for range in &mut kept {
            end = end.max(range.1);
            range.1 = end;
        }
        for (start, size) in replaced.filter(|&(_, size)| size != 0) {
            let after = kept.partition_point(|&(at, _)| at < start.saturating_add(size));
            if after != 0 && kept[after - 1].1 > start {
                return Err("a changed range overlaps storage owned by another object after a donation".into());
            }
        }
        Ok(())
    }

    pub fn end(&self) -> u64 {
        let segments = [self.code, self.rodata, self.data].map(|a| a.offset() + a.capacity());
        (self.regions.iter()).map(|r| r.offset + r.capacity).chain(segments).max().unwrap_or(0)
    }

    /// Room for `size` bytes of region `name`: where it is while it fits,
    /// else at the end of the file with room to grow, keeping its origin.
    /// Returns its file offset and whether it moved.
    pub fn make_room(&mut self, name: &[u8], size: u64, slack: u64) -> (u64, bool) {
        let at = self.regions.iter().position(|r| r.name == name);
        if let Some(region) = at.map(|i| &mut self.regions[i])
            && region.capacity >= size
        {
            region.size = size;
            return (region.offset, false);
        }
        let offset = self.end().div_ceil(8) * 8;
        let (origin, origin_size) = at.map_or((0, 0), |i| {
            let old = self.regions.remove(i);
            (old.origin, old.origin_size)
        });
        self.regions.push(Region {
            name: name.to_vec(),
            offset,
            size,
            capacity: size + size / 4 + slack,
            origin,
            origin_size,
        });
        (offset, true)
    }
}

const MAGIC: &[u8; 8] = b"BALDERPY";
/// The encoding ends with a checksum of all that precedes it: a patch
/// calls and loads through the addresses the state names, so one damaged
/// on disk (a zeroed byte moved a function 256 KiB) takes a full link.
const CHECK: usize = 4;

/// Where the state of the output that the cache at `cache` records is kept.
pub fn beside(cache: &std::path::Path) -> std::path::PathBuf {
    bald_input_cache_io::side_file(cache, ".elf-replace")
}

/// The absence of the entire trailer denotes a legacy state. A known
/// empty selection writes an explicit zero count.
pub fn write_members(selected: Option<&[impl AsRef<[u8]>]>, write: &mut impl FnMut(&[u8])) {
    if let Some(members) = selected {
        write(&(members.len() as u64).to_le_bytes());
        for key in members {
            let bytes = key.as_ref();
            write(&(bytes.len() as u64).to_le_bytes());
            write(bytes);
        }
    }
}

/// Visit the exact owner keys stored in the trailing member list. A
/// missing trailer returns false and an authoritative empty list returns true.
pub fn read_members<'a>(trailer: &'a [u8], key: &mut impl FnMut(&'a [u8]) -> Result<(), Failure>) -> Option<bool> {
    let mut r = Reader(trailer);
    if r.0.is_empty() {
        return Some(false);
    }
    for _ in 0..r.count()? {
        key(r.bytes()?).ok()?;
    }
    r.0.is_empty().then_some(true)
}

impl State {
    /// Write the state beside its place by `cache`'s side, for `staged` to
    /// put there: a patch of a large image writes its 15 MB while it
    /// writes the output.
    pub fn stage(&self, cache: &std::path::Path) -> bool {
        self.stage_image(cache).is_some()
    }

    pub fn stage_image(&self, cache: &std::path::Path) -> Option<Saved> {
        // An archive ledger still describes the published image throughout
        // staging. Keep it until atomic replacement. Large optional state
        // can unlink first to avoid writeback on rename over an existing file.
        if self.selected_members.is_none() {
            let _ = std::fs::remove_file(beside(cache));
        }
        let (bytes, revision) = self.encoded();
        let temporary = bald_input_cache_io::side_file(cache, ".elf-replace.tmp");
        let create = bald_input_cache_io::create_regular;
        let (mut file, name) = bald_atomic_write::Registered::create(&temporary, create).ok()?;
        name.keep();
        std::io::Write::write_all(&mut file, &bytes).ok()?;
        Some(Saved { revision: Some(revision) })
    }
    /// Publish a required ledger atomically or retain the last complete one.
    pub fn publish_stage(&self, cache: &std::path::Path, written: bool) -> bool {
        Self::finish_stage(cache, written, self.selected_members.is_some())
    }

    fn finish_stage(cache: &std::path::Path, written: bool, keep_prior: bool) -> bool {
        let saved = beside(cache);
        let temporary = bald_input_cache_io::side_file(cache, ".elf-replace.tmp");
        let renamed = written && std::fs::rename(&temporary, &saved).is_ok();
        if !renamed {
            let _ = std::fs::remove_file(&temporary);
        }
        bald_output_stage::cleanup::forget(&temporary);
        if renamed {
            return true;
        }
        if !keep_prior {
            let _ = std::fs::remove_file(&saved);
            let _ = calls::invalidate(cache);
        }
        false
    }
    /// Add `verified` to the members the state knows unchanged; a member a
    /// patch placed is its record's.
    /// A state that holds only `members` known unchanged, for the output
    /// of `generation` and `output_size`.
    pub fn ledger(generation: [u8; 16], output_size: u64, members: &[(String, u64)]) -> Self {
        Self { generation, output_size, unchanged: std::sync::Arc::new(members.to_vec()), ..Self::default() }
    }
    pub fn into_unchanged(self) -> Vec<(String, u64)> {
        std::sync::Arc::unwrap_or_clone(self.unchanged)
    }
    pub fn remember(&mut self, verified: Vec<(String, u64)>) {
        // Most patches verify nothing new: then the shared list stays, uncopied.
        let listed = |key: &str| self.unchanged.binary_search_by(|(known, _)| known.as_str().cmp(key)).is_ok();
        if verified.is_empty()
            && self.unchanged.is_sorted_by(|a, b| a.0 < b.0)
            && !self.objects.iter().any(|object| listed(&object.key))
        {
            return;
        }
        let placed: std::collections::BTreeSet<&str> = self.objects.iter().map(|o| o.key.as_str()).collect();
        // In the order of their keys, the last said of a key kept: what was
        // known is in that order already, so the sort only places the new.
        let mut known = std::sync::Arc::unwrap_or_clone(std::mem::take(&mut self.unchanged));
        known.extend(verified);
        known.retain(|(key, _)| !placed.contains(key.as_str()));
        known.sort_by(|a, b| a.0.cmp(&b.0));
        known.reverse();
        known.dedup_by(|a, b| a.0 == b.0);
        known.reverse();
        self.unchanged = std::sync::Arc::new(known);
    }
    pub fn remember_for_image(
        &mut self,
        cache: &std::path::Path,
        verified: Vec<(String, u64)>,
    ) -> Result<Option<std::num::NonZeroU128>, String> {
        self.remember(verified);
        let saved = self.save_image(cache);
        if saved.is_none() && self.selected_members.is_some() {
            return Err("cannot save the selected archive members".into());
        }
        Ok(saved.unwrap_or(UNPUBLISHED).revision)
    }

    pub fn save(&self, cache: &std::path::Path) -> bool {
        self.save_image(cache).is_some()
    }

    pub fn save_image(&self, cache: &std::path::Path) -> Option<Saved> {
        let staged = self.stage_image(cache);
        self.publish_stage(cache, staged.is_some()).then_some(staged).flatten()
    }
    /// Recognize an output's state header without decoding its body.
    fn identifies(bytes: &[u8], generation: &[u8; 16], output_size: u64) -> bool {
        bytes.starts_with(MAGIC)
            && bytes.get(8..24) == Some(generation.as_slice())
            && bytes.get(24..32) == Some(output_size.to_le_bytes().as_slice())
    }
    /// A bounded header probe excludes owned or unreadable state from in-place edits.
    pub fn blocks_in_place(path: &std::path::Path, generation: &[u8; 16], output_size: u64) -> bool {
        use std::io::Read as _;
        let mut header = [0; 32];
        match bald_input_cache_io::open_regular::<false>(path).and_then(|mut file| file.read_exact(&mut header)) {
            Ok(()) => !header.starts_with(MAGIC) || Self::identifies(&header, generation, output_size),
            Err(error) => error.kind() != std::io::ErrorKind::NotFound,
        }
    }
    pub fn fetch_for_image(
        path: std::path::PathBuf,
        (generation, output_size, revision): ([u8; 16], u64, Option<std::num::NonZeroU128>),
        parallel: bool,
    ) -> Fetching {
        let small = path.metadata().is_ok_and(|file| file.len() <= 256 << 10);
        Self::schedule(parallel, small, move || Self::read_for_image(&path, &generation, output_size, revision))
    }

    fn schedule(
        parallel: bool,
        small: bool,
        read: impl FnOnce() -> Result<Option<State>, String> + Clone + Send + 'static,
    ) -> Fetching {
        let unread = "the re-placement state is unreadable";
        // Read here, if no thread can be had.
        let wait: Wait = if parallel && !small {
            match std::thread::Builder::new().spawn(read.clone()) {
                Ok(worker) => Box::new(move || worker.join().map_err(|_| unread)?),
                Err(_) => Box::new(read),
            }
        } else {
            Box::new(read)
        };
        Fetching(bald_par::Mutex::new(Some(wait)), small)
    }
    /// Ignore unrelated state; a matching malformed body requires a full link.
    pub fn read_matching(
        path: &std::path::Path,
        generation: &[u8; 16],
        output_size: u64,
    ) -> Result<Option<Self>, String> {
        Ok(Self::read_record(path, generation, output_size)?.map(|(state, _)| state))
    }

    pub fn read_for_image(
        path: &std::path::Path,
        generation: &[u8; 16],
        output_size: u64,
        expected: Option<std::num::NonZeroU128>,
    ) -> Result<Option<Self>, String> {
        let record = Self::read_record(path, generation, output_size)?;
        // The input cache names its image's state: a missing one, or another
        // output's, does not do. Where it names none, a ledger is another's.
        let matches = match expected {
            Some(expected) => record.as_ref().is_some_and(|(_, actual)| *actual == expected),
            None => record.as_ref().is_none_or(|(state, _)| state.selected_members.is_none()),
        };
        if !matches {
            return Err("the re-placement state does not match the committed output".into());
        }
        Ok(record.map(|(state, _)| state))
    }

    fn read_record(
        path: &std::path::Path,
        generation: &[u8; 16],
        output_size: u64,
    ) -> Result<Option<(Self, std::num::NonZeroU128)>, String> {
        let file = match bald_input_cache_io::open_regular::<false>(path) {
            Ok(file) => file,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(_) => return Err("the re-placement state is unreadable".into()),
        };
        // Mapped, not read: a large program's is 15 MB, and reading it into
        // memory to take it apart again was 35 ms of each of its patches.
        // SAFETY: the file is written whole beside its place and renamed
        // there; no writer changes the bytes of the one that is open.
        let bytes = unsafe { memmap2::Mmap::map(&file) }.map_err(|_| "the re-placement state is unreadable")?;
        if bytes.len() < 32 || !bytes.starts_with(MAGIC) {
            // The full link this refuses for writes the records the next
            // patch reads; left, a state of another format (one an older
            // bald wrote) refused every patch after it, full link after
            // full link.
            drop(bytes);
            let _ = std::fs::remove_file(path);
            return Err("the re-placement state header is unreadable".into());
        }
        if !Self::identifies(&bytes, generation, output_size) {
            return Ok(None);
        }
        Self::decoded(&bytes).map(Some).ok_or_else(|| "the matching re-placement state is malformed".into())
    }
    pub fn encode(&self) -> Vec<u8> {
        self.encoded().0
    }

    fn encoded(&self) -> (Vec<u8>, std::num::NonZeroU128) {
        let mut w = Writer(MAGIC.to_vec());
        w.0.extend_from_slice(&self.generation);
        w.u64(self.output_size);
        let fixed = [self.code, self.rodata, self.data, self.relro, self.eh_frame, self.eh_frame_hdr, self.rela_dyn];
        for area in fixed.into_iter().chain([self.relr]).chain(self.dynamic) {
            w.area(area);
        }
        for array in &self.arrays {
            array.write(&mut w);
        }
        for value in self.original_symbols {
            w.u64(value);
        }
        w.u64(self.empty_abbreviations.unwrap_or(u64::MAX));
        w.u64(u64::from(self.bounds_unused));
        w.u64(u64::from(self.shared_ownership));
        w.u64(self.imports.len() as u64);
        for name in &self.imports {
            w.bytes(name);
        }
        w.u64(self.regions.len() as u64);
        for region in &self.regions {
            w.bytes(&region.name);
            w.u64(region.offset);
            w.u64(region.size);
            w.u64(region.capacity);
            w.u64(region.origin);
            w.u64(region.origin_size);
        }
        w.u64(self.objects.len() as u64);
        for object in &self.objects {
            w.bytes(object.key.as_bytes());
            w.u64(object.hash);
            w.u64(object.ranges.len() as u64);
            for &(address, size, executable) in &object.ranges {
                w.u64(address);
                w.u64(size);
                w.u64(u64::from(executable));
            }
            w.u64(object.tls.len() as u64);
            for &(at, size) in &object.tls {
                w.u64(at);
                w.u64(size);
            }
            w.u64(object.locals.len() as u64);
            for name in &object.locals {
                w.bytes(name);
            }
            w.u64(object.outside.len() as u64);
            for (name, address) in &object.outside {
                w.bytes(name);
                w.u64(*address);
            }
            w.u64(object.names.len() as u64);
            for name in &object.names {
                w.bytes(&name.name);
                w.u64(name.address.0);
                w.u64(name.room);
                w.u64(
                    u64::from(name.function)
                        | u64::from(name.weak) << 1
                        | u64::from(name.visibility & 3) << 2
                        | u64::from(name.shared) << 4,
                );
                w.u64(name.body.0);
            }
            for names in [&object.undefined, &object.weak_undefined, &object.used, &object.spare]
                .into_iter()
                .chain([&object.ahead, &object.behind])
            {
                w.u64(names.len() as u64);
                names.iter().for_each(|name| w.bytes(name));
            }
            let calls = object.gnu_calls.as_deref().map(Vec::as_slice).unwrap_or_default();
            w.u64(object.gnu_calls.as_ref().map_or(0, |calls| calls.len() as u64 + 1));
            for &(len, hash, confirm) in calls {
                w.u64(u64::from(len));
                w.u64(hash);
                w.u64(confirm);
            }
            w.u64(u64::from(object.owner) | u64::from(object.outdated) << 32);
            w.u64(object.debug.len() as u64);
            for (section, offset, size) in &object.debug {
                w.bytes(section);
                w.u64(*offset);
                w.u64(*size);
            }
            match &object.present {
                Some(present) => {
                    w.u64(present.len() as u64);
                    for &(index, address) in present {
                        w.u64(index);
                        w.u64(address);
                    }
                }
                None => w.u64(u64::MAX),
            }
            w.u64(object.tls_shape);
            w.u64(object.tls_uses);
            w.u64(object.tls_read.len() as u64);
            for &(kind, (len, hash, check)) in &object.tls_read {
                [u64::from(kind), u64::from(len), hash, check].into_iter().for_each(|word| w.u64(word));
            }
            w.u64(object.quiet);
            w.u64(object.placed.len() as u64);
            for &(index, address) in &object.placed {
                w.u64(u64::from(index));
                w.u64(address);
            }
            w.u64(object.notes);
        }
        w.u64(self.unchanged.len() as u64);
        for (key, hash) in self.unchanged.iter() {
            w.bytes(key.as_bytes());
            w.u64(*hash);
        }
        write_members(self.selected_members.as_deref(), &mut |bytes| w.0.extend_from_slice(bytes));
        let (id, check) = bald_input_cache_check::blob_identity(&w.0);
        w.0.extend_from_slice(&check.to_le_bytes());
        (w.0, id)
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        Self::decoded(bytes).map(|(state, _)| state)
    }
    fn decoded(bytes: &[u8]) -> Option<(Self, std::num::NonZeroU128)> {
        let (bytes, check) = bytes.split_at_checked(bytes.len().checked_sub(CHECK)?)?;
        let (id, checksum) = bald_input_cache_check::blob_identity(bytes);
        if checksum.to_le_bytes() != *check {
            return None;
        }
        let rest = bytes.strip_prefix(MAGIC)?;
        let (generation, rest) = rest.split_at_checked(16)?;
        let mut r = Reader(rest);
        let mut state = State {
            generation: generation.try_into().ok()?,
            output_size: r.u64()?,
            code: r.area()?,
            rodata: r.area()?,
            data: r.area()?,
            relro: r.area()?,
            eh_frame: r.area()?,
            eh_frame_hdr: r.area()?,
            rela_dyn: r.area()?,
            relr: r.area()?,
            dynamic: [r.area()?, r.area()?, r.area()?, r.area()?, r.area()?],
            arrays: [Array::read(&mut r)?, Array::read(&mut r)?],
            original_symbols: [r.u64()?, r.u64()?, r.u64()?, r.u64()?, r.u64()?],
            empty_abbreviations: Some(r.u64()?).filter(|&at| at != u64::MAX),
            bounds_unused: r.u64()? == 1,
            shared_ownership: r.u64()? == 1,
            ..State::default()
        };
        for _ in 0..r.count()? {
            state.imports.push(r.bytes()?.to_vec());
        }
        for _ in 0..r.count()? {
            state.regions.push(Region {
                name: r.bytes()?.to_vec(),
                offset: r.u64()?,
                size: r.u64()?,
                capacity: r.u64()?,
                origin: r.u64()?,
                origin_size: r.u64()?,
            });
        }
        for _ in 0..r.count()? {
            let key = String::from_utf8(r.bytes()?.to_vec()).ok()?;
            let hash = r.u64()?;
            let mut object = Object { key, hash, ..Object::default() };
            for _ in 0..r.count()? {
                object.ranges.push((r.u64()?, r.u64()?, r.u64()? != 0));
            }
            for _ in 0..r.count()? {
                object.tls.push((r.u64()?, r.u64()?));
            }
            for _ in 0..r.count()? {
                object.locals.push(r.bytes()?.to_vec());
            }
            for _ in 0..r.count()? {
                object.outside.push((r.bytes()?.to_vec(), r.u64()?));
            }
            for _ in 0..r.count()? {
                let (name, address, room, kind) = (r.bytes()?.to_vec(), r.u64()?, r.u64()?, r.u64()?);
                let (function, weak, body) = (kind & 1 != 0, kind & 2 != 0, r.u64()?);
                let (visibility, shared) = ((kind >> 2) as u8 & 3, kind & 16 != 0);
                let (address, body) = (EntryAddress(address), BodyAddress(body));
                object.names.push(Name { name, address, room, function, weak, visibility, shared, body });
            }
            let lists = [&mut object.undefined, &mut object.weak_undefined, &mut object.used, &mut object.spare];
            for names in lists.into_iter().chain([&mut object.ahead, &mut object.behind]) {
                for _ in 0..r.count()? {
                    names.push(r.bytes()?.to_vec());
                }
            }
            let call_count = r.count()?;
            if call_count != 0 {
                let mut calls = Vec::new();
                for _ in 1..call_count {
                    calls.push((u32::try_from(r.u64()?).ok()?, r.u64()?, r.u64()?));
                }
                object.gnu_calls = Some(Box::new(calls));
            }
            let owner = r.u64()?;
            object.owner = owner as u32;
            object.outdated = match owner >> 32 {
                0 => false,
                1 => true,
                _ => return None,
            };
            for _ in 0..r.count()? {
                object.debug.push((r.bytes()?.to_vec(), r.u64()?, r.u64()?));
            }
            let present = r.u64()?;
            if present != u64::MAX {
                let mut entries = Vec::new();
                for _ in 0..present {
                    entries.push((r.u64()?, r.u64()?));
                }
                object.present = Some(entries);
            }
            object.tls_shape = r.u64()?;
            object.tls_uses = r.u64()?;
            for _ in 0..r.count()? {
                let (kind, len) = (u8::try_from(r.u64()?).ok()?, u32::try_from(r.u64()?).ok()?);
                object.tls_read.push((kind, (len, r.u64()?, r.u64()?)));
            }
            object.quiet = r.u64()?;
            for _ in 0..r.count()? {
                object.placed.push((u32::try_from(r.u64()?).ok()?, r.u64()?));
            }
            object.notes = r.u64()?;
            state.objects.push(object);
        }
        let mut unchanged = Vec::new();
        for _ in 0..r.count()? {
            let key = String::from_utf8(r.bytes()?.to_vec()).ok()?;
            unchanged.push((key, r.u64()?));
        }
        state.unchanged = std::sync::Arc::new(unchanged);
        let mut members = Vec::new();
        if read_members(r.0, &mut |key| {
            members.push(std::str::from_utf8(key).map_err(|_| Failure::Malformed)?.to_owned());
            Ok(())
        })? {
            state.selected_members = Some(members);
        }
        Some((state, id))
    }
}
