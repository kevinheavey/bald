use bald_elf_replace_counters::RefusalBackoff;
use bald_failure::Failure;
use bald_input_load::InputContext;
use bald_output_side::{read_bounded, save_bytes, save_with};
use bald_pe_write_plan::StateBytes;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

fn named_path(cache: bald_input_cache_state::CacheRead<'_>, suffix: &str) -> Option<PathBuf> {
    Some(bald_input_cache_io::side_file(cache.cache_path()?, suffix))
}

fn hot_path(cache: bald_input_cache_state::CacheRead<'_>) -> Option<PathBuf> {
    named_path(cache, ".pe-hot")
}

fn reserve_path(cache: bald_input_cache_state::CacheRead<'_>) -> Option<PathBuf> {
    named_path(cache, ".pe-reserve")
}

/// How much more room than its default each output section's reserve gets
/// (`<cache>.pe-reserve`, a section name and a factor per line): a reserve
/// that ran out gets twice as much at the next full link, up to 16 times.
pub fn reserve_scales(context: &InputContext<'_>) -> Vec<(Vec<u8>, u32)> {
    reserve_path(context.cache_read())
        .and_then(|path| read_bounded::<{ 1 << 16 }>(&path))
        .and_then(|bytes| String::from_utf8(bytes).ok())
        .map(|text| parse_scales(&text))
        .unwrap_or_default()
}

fn parse_scales(text: &str) -> Vec<(Vec<u8>, u32)> {
    text.lines()
        .filter_map(|line| {
            let (name, scale) = line.rsplit_once(' ')?;
            let scale = scale.parse::<u32>().ok()?;
            (1..=16).contains(&scale).then(|| (name.as_bytes().to_vec(), scale))
        })
        .collect()
}

/// Double the reserve the next full link leaves in output section `name`.
pub fn grow_reserve(context: &InputContext<'_>, name: &[u8]) {
    let Some(path) = reserve_path(context.cache_read()) else {
        return;
    };
    let mut scales = reserve_scales(context);
    match scales.iter_mut().find(|(n, _)| n == name) {
        Some((_, scale)) => *scale = scale.saturating_mul(2).min(16),
        None => scales.push((name.to_vec(), 2)),
    }
    let text: String = scales.iter().map(|(n, s)| format!("{} {s}\n", String::from_utf8_lossy(n))).collect();
    let _ = save_bytes(&path, text.as_bytes());
}

/// At most this many archive members keep patch records between links.
const HOT_LIMIT: usize = 512;

/// Hot members' bytes stay within this share of the link's objects', or
/// within `HOT_FLOOR`, where slots cost little either way.
const HOT_SHARE: u64 = 16;
const HOT_FLOOR: u64 = 64 << 20;

/// The objects a full incremental link records in detail beyond its loose
/// inputs: archive members that recent patches found changed, newest
/// first, while their bytes (`sizes`, every object's) stay within
/// `1 / HOT_SHARE` of all objects'. Each takes a growth slot of half its
/// size or more and its detail in the patch state: a long run of patches to
/// a Debug clang.exe marked 445 members hot, which doubled its code and made
/// the state five times larger, slowing every later patch and full link. A
/// member past the budget still patches from where it lies.
pub fn hot_objects(
    context: &InputContext<'_>,
    sizes: &rustc_hash::FxHashMap<&str, u64>,
) -> rustc_hash::FxHashSet<String> {
    let text = hot_path(context.cache_read())
        .and_then(|path| read_bounded::<{ 1 << 20 }>(&path))
        .and_then(|bytes| String::from_utf8(bytes).ok())
        .unwrap_or_default();
    let budget = (sizes.values().sum::<u64>() / HOT_SHARE).max(HOT_FLOOR);
    let mut spent = 0u64;
    let mut hot = rustc_hash::FxHashSet::default();
    for name in text.lines() {
        let Some(&size) = sizes.get(name) else { continue };
        spent = spent.saturating_add(size);
        if spent > budget {
            break;
        }
        hot.insert(name.to_owned());
    }
    hot
}

/// Put `names` at the front of the hot list, so the full link that follows
/// a missed patch records them and their next edit can patch.
pub fn mark_hot(context: &InputContext<'_>, names: &[String]) {
    let Some(path) = hot_path(context.cache_read()) else {
        return;
    };
    let old = read_bounded::<{ 1 << 20 }>(&path).and_then(|bytes| String::from_utf8(bytes).ok()).unwrap_or_default();
    let mut seen = rustc_hash::FxHashSet::default();
    let mut text = String::new();
    for name in names.iter().map(String::as_str).chain(old.lines()) {
        if seen.len() < HOT_LIMIT && !name.contains('\n') && seen.insert(name) {
            text.push_str(name);
            text.push('\n');
        }
    }
    let _ = save_bytes(&path, text.as_bytes());
}

pub fn patch_path(cache: bald_input_cache_state::CacheRead<'_>) -> Option<PathBuf> {
    named_path(cache, ".pe-patch")
}
/// The largest re-placing state and in-place snapshot a patch reads. A
/// full link writes neither when bigger: a stale one goes instead, since
/// no patch could use it.
pub const STATE_LIMIT: usize = 1 << 30;
use bald_pe_incr_container::SNAPSHOT_LIMIT;

/// Where the re-placing patch's state (`bald_pe_incr_state`) is kept.
pub fn state_path(cache: bald_input_cache_state::CacheRead<'_>) -> Option<PathBuf> {
    named_path(cache, ".pe-incr")
}

/// Where the checksum of the re-placing state is kept: a state damaged on
/// disk, which a patch would read as some other link's, is not read.
pub fn state_check_path(cache: bald_input_cache_state::CacheRead<'_>) -> Option<PathBuf> {
    named_path(cache, ".pe-incr-check")
}

/// Read a changed input or a patch state of a size bounded by the caller.
/// A state can be hundreds of MiB and its tail is rewritten in place.
/// Read it into private memory, sharing the page faults across workers.
pub fn read_whole(par: &bald_par::Par, file: &std::fs::File, size: u64) -> Option<Vec<u8>> {
    use rayon::prelude::*;
    let mut data = vec![0u8; usize::try_from(size).ok()?];
    if size < 2 << 20 {
        bald_parallel_reads::read_exact_at(file, &mut data, 0).ok()?;
        return Some(data);
    }
    let reads = bald_parallel_reads::ParallelReads::new(file);
    par.chunks_mut(&mut data, 1 << 20)
        .enumerate()
        .try_for_each(|(k, chunk)| reads.read_exact_at(chunk, (k << 20) as u64))
        .ok()?;
    Some(data)
}

/// The re-placing state, if its checksum says it is what a link wrote.
pub fn read_state(par: &bald_par::Par, cache: bald_input_cache_state::CacheRead<'_>) -> Option<Vec<u8>> {
    let file = bald_input_cache_io::open_regular::<false>(&state_path(cache)?).ok()?;
    let size = file.metadata().ok()?.len();
    if size > STATE_LIMIT as u64 {
        return None;
    }
    let bytes = read_whole(par, &file, size)?;
    if file.metadata().ok()?.len() != size {
        return None;
    }
    let check = read_bounded::<4>(&state_check_path(cache)?)?;
    (check == bald_input_cache_check::blob_check(&bytes).to_le_bytes()).then_some(bytes)
}

/// Save the checksum of the state as it is now on disk.
fn save_check(cache: bald_input_cache_state::CacheRead<'_>, check: u32) -> Result<(), Failure> {
    save_bytes(&state_check_path(cache).ok_or(Failure::Unproven)?, &check.to_le_bytes())
}

/// Drop the re-placing state before a full link writes the image: should
/// the link fail to write a new one, no patch reads the old.
pub fn forget_state(context: &InputContext<'_>) {
    bald_pe_relink_artifact::forget(context);
    (context.cache_read().cache_path().into_iter()).for_each(bald_pe_relink_warnings::forget);
    for path in (state_path(context.cache_read()).into_iter())
        .chain(state_check_path(context.cache_read()))
        .chain(uses_paths(context.cache_read()).into_iter().flatten())
    {
        let _ = std::fs::remove_file(path);
    }
}

/// Where the re-placing state's use-count tables (`bald_pdb_uses`) are kept.
pub fn uses_paths(cache: bald_input_cache_state::CacheRead<'_>) -> Option<[PathBuf; 2]> {
    let path = state_path(cache)?;
    Some([".types", ".globals"].map(|suffix| {
        let mut path = path.clone().into_os_string();
        path.push(suffix);
        PathBuf::from(path)
    }))
}

/// Save a full link's re-placing state, or say why it could not be.
pub fn save_state(
    context: &InputContext<'_>,
    state: StateBytes,
    uses: Option<&[Vec<u8>; 2]>,
    snapshot: Option<&[u8]>,
) -> Result<bool, String> {
    let churn = bald_input_cache_state::args_identity(context.cache_read()).map_or(0, |args| args.churn_args_hash());
    if let StateBytes::Whole(bytes) = &state
        && let Some(packed) =
            snapshot.filter(|s| !s.is_empty()).and_then(|s| bald_pe_incr_container::pack(bytes, s, uses, churn))
        && let Some(path) = state_path(context.cache_read())
    {
        if save_bytes(&path, &packed).is_err()
            || save_check(context.cache_read(), bald_input_cache_check::blob_check(&packed)).is_err()
        {
            forget_state(context);
            return Err("cannot publish packed incremental state".into());
        }
        if let Some(path) = patch_path(context.cache_read())
            && let Err(error) = std::fs::remove_file(&path)
            && error.kind() != std::io::ErrorKind::NotFound
        {
            forget_state(context);
            return Err("cannot retire the previous patch snapshot".into());
        }
        if let Some(path) = churn_path(context.cache_read()) {
            let _ = std::fs::remove_file(path);
        }
        return Ok(true);
    }

    // The PDB's use counts, if it has a PDB to patch: without them a patch
    // would retire nothing, or the wrong records, so it links in full.
    if let Some(paths) = uses_paths(context.cache_read()) {
        let saved = match uses {
            Some(uses) => (paths.iter().zip(uses)).all(|(p, b)| save_bytes(p, b).is_ok()),
            None => paths.iter().all(|path| std::fs::remove_file(path).is_ok() || !path.exists()),
        };
        if !saved {
            forget_state(context);
            return Err("cannot write the incremental link's use counts".into());
        }
    }
    if let Some(path) = state_path(context.cache_read()) {
        let (mut len, mut check) = (0, bald_input_cache_check::BlobCheck::default());
        let saved = save_with(&path, |file| {
            let mut write = |piece: &[u8]| {
                len += piece.len();
                if len > STATE_LIMIT {
                    return Err(std::io::ErrorKind::FileTooLarge.into());
                }
                check.write(piece);
                std::io::Write::write_all(file, piece)
            };
            match state {
                StateBytes::Whole(bytes) => write(&bytes),
                StateBytes::Streamed(stream) => stream(&mut write),
            }
        });
        if len > STATE_LIMIT {
            let _ = std::fs::remove_file(&path);
        } else if saved.is_err() || save_check(context.cache_read(), check.finish()).is_err() {
            let _ = std::fs::remove_file(&path);
            return Err(format!("cannot write the incremental link state {}", path.display()));
        }
    }
    if let Some(path) = churn_path(context.cache_read())
        && let Some(args) = bald_input_cache_state::args_identity(context.cache_read())
    {
        let _ = save_bytes(&path, &args.churn_args_hash().to_le_bytes());
    }
    Ok(false)
}

/// Where the arguments' hash without rustc's codegen-unit objects is kept
/// (`ArgumentIdentity::churn_args_hash`), for links whose set of those
/// objects changed.
fn churn_path(cache: bald_input_cache_state::CacheRead<'_>) -> Option<PathBuf> {
    named_path(cache, ".pe-churn")
}

/// Save a snapshot the patch can read back, or drop any older copy. One that
/// passed the limit while it was recorded is empty.
pub fn save_patch(context: &InputContext<'_>, bytes: &[u8]) {
    let Some(path) = patch_path(context.cache_read()) else { return };
    if bytes.is_empty() || bytes.len() > SNAPSHOT_LIMIT {
        let _ = std::fs::remove_file(path);
    } else {
        let _ = save_bytes(&path, bytes);
    }
}

/// Prefer the ordinary snapshot; packed PE32 snapshots preload their state so
/// a patch reads its publication only once.
pub fn load(par: &bald_par::Par, cache: bald_input_cache_state::CacheRead<'_>) -> (Option<Vec<u8>>, Option<Vec<u8>>) {
    if let Some(snapshot) = patch_path(cache).and_then(|p| read_bounded::<SNAPSHOT_LIMIT>(&p)) {
        return (Some(snapshot), None);
    }
    let state = read_state(par, cache);
    let snapshot =
        state.as_deref().and_then(bald_pe_incr_container::View::parse).and_then(|p| p.snapshot().map(<[u8]>::to_vec));
    (snapshot, state)
}
pub fn churn_hash(cache: bald_input_cache_state::CacheRead<'_>) -> Option<[u8; 8]> {
    use std::io::Read;
    if let Some(bytes) = churn_path(cache).and_then(|p| read_bounded::<8>(&p)) {
        return bytes.try_into().ok();
    }
    let mut file = bald_input_cache_io::open_regular::<false>(&state_path(cache)?).ok()?;
    let mut header = [0; 72];
    file.read_exact(&mut header).ok()?;
    if &header[..8] != b"BPEBUNDL" {
        return None;
    }
    header[64..72].try_into().ok()
}

/// The `.res` files a full incremental link built its resources from, alone
/// (`<cache>.pe-resources`): no resource object went into them, nor an
/// embedded manifest, so a patch can build them again from these files.
#[derive(Debug, PartialEq)]
pub struct ResourceInputs {
    pub machine: u16,
    pub dll: bool,
    pub lld_mingw: bool,
    pub paths: Vec<String>,
}

/// Record the full link's `ResourceInputs` from its `.res` `files`, unless
/// it `merged` resource objects or an embedded manifest into them.
pub fn note_resources(
    context: &InputContext<'_>,
    files: &[(PathBuf, &[u8])],
    merged: bool,
    (machine, dll, lld_mingw): (u16, bool, bool),
) {
    let paths: Vec<String> = files.iter().filter_map(|(path, _)| path.to_str().map(str::to_owned)).collect();
    let usable = !merged
        && !files.is_empty()
        && paths.len() == files.len()
        && files.iter().all(|(p, _)| context.resolve(p).is_file());
    save_resources(context.cache_read(), usable.then_some(&ResourceInputs { machine, dll, lld_mingw, paths }));
}

fn save_resources(cache: bald_input_cache_state::CacheRead<'_>, inputs: Option<&ResourceInputs>) {
    let Some(path) = named_path(cache, ".pe-resources") else { return };
    match inputs.filter(|inputs| inputs.paths.iter().all(|path| !path.contains('\n'))) {
        Some(inputs) => {
            let mut text = format!("{} {} {}\n", inputs.machine, u8::from(inputs.dll), u8::from(inputs.lld_mingw));
            for path in &inputs.paths {
                text.push_str(path);
                text.push('\n');
            }
            let _ = save_bytes(&path, text.as_bytes());
        }
        None => {
            let _ = std::fs::remove_file(path);
        }
    }
}

pub fn read_resources(cache: bald_input_cache_state::CacheRead<'_>) -> Option<ResourceInputs> {
    let bytes = read_bounded::<{ 1 << 20 }>(&named_path(cache, ".pe-resources")?)?;
    let text = String::from_utf8(bytes).ok()?;
    let mut lines = text.lines();
    let mut head = lines.next()?.split(' ');
    let machine = head.next()?.parse().ok()?;
    let dll = head.next()? == "1";
    let lld_mingw = head.next()? == "1";
    Some(ResourceInputs { machine, dll, lld_mingw, paths: lines.map(str::to_owned).collect() })
}

fn cost_path(cache: bald_input_cache_state::CacheRead<'_>) -> Option<PathBuf> {
    named_path(cache, ".pe-cost")
}

/// What links of this output cost (`<cache>.pe-cost`), in microseconds:
/// its last full link, and as running averages a patch's fixed cost and
/// its cost per changed input. A patch of many changed inputs can cost more
/// than the full link it stands in for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Costs {
    pub full: u64,
    pub base: u64,
    pub per_input: u64,
    /// The patches stopped for what they were predicted to cost. Only
    /// patches correct the averages, so one is tried after 4 such links,
    /// then after 8, and so on to 64: a patch held up by a flushing disk
    /// would otherwise be the output's last.
    pub retry: RefusalBackoff,
    /// The bytes of the PDB the first patch after a full link found, or 0.
    pub pdb: u64,
}

/// The inputs of the patch this process's link tries though it was
/// predicted to lose, or 0.
static TRIED: AtomicU64 = AtomicU64::new(0);

/// A PDB may grow by this much before a full link is to make it small
/// again: small ones grow by many times their size in a few edits.
const GROWTH: u64 = 8 << 20;

impl Costs {
    pub fn read(cache: bald_input_cache_state::CacheRead<'_>) -> Self {
        let bytes = cost_path(cache).and_then(|path| read_bounded::<48>(&path)).unwrap_or_default();
        let (words, _) = bytes.as_chunks::<8>();
        let &[full, base, per_input, refused, skip, pdb] = words else { return Self::default() };
        let [full, base, per_input, refused, skip, pdb] =
            [full, base, per_input, refused, skip, pdb].map(u64::from_le_bytes);
        let count = |word: u64| u32::try_from(word).unwrap_or(u32::MAX);
        Self { full, base, per_input, retry: RefusalBackoff::decode(count(refused), count(skip)), pdb }
    }

    fn save(self, cache: bald_input_cache_state::CacheRead<'_>) {
        if let Some(path) = cost_path(cache) {
            let skip = self.retry.words().1;
            let words = [self.full, self.base, self.per_input, self.retry.word().into(), skip.into(), self.pdb];
            let _ = save_bytes(&path, &words.map(u64::to_le_bytes).concat());
        }
    }

    /// What a patch of `inputs` changed inputs is predicted to take. Until
    /// patches of several inputs have run, each input is taken to cost a
    /// 32nd of the full link (Godot's cost about a 22nd): a first commit that
    /// changed a common header is otherwise tried, and its patch can take
    /// seconds.
    fn predicted(self, inputs: u64) -> u64 {
        self.base.saturating_add(self.each().saturating_mul(inputs))
    }

    fn each(self) -> u64 {
        if self.per_input == 0 { self.full / 32 } else { self.per_input }
    }

    /// Whether a patch of `inputs` changed inputs is predicted to take
    /// longer than a full link. Links of under 100 ms have little to save,
    /// and their times are mostly noise.
    pub fn patch_loses(self, inputs: usize) -> bool {
        self.full >= 100_000 && self.predicted(inputs as u64) > self.full
    }

    /// Whether the next patch predicted to lose is one to try.
    fn due(self) -> bool {
        self.retry.words().0 != 0 && self.retry.words().1 == 0
    }

    /// Whether to link in full rather than patch `inputs` inputs: where the
    /// patch loses, unless it is one to try. One predicted to take four full
    /// links costs too much to try. The caller counts it (`note_stopped`).
    pub fn stops_patch(self, inputs: usize) -> bool {
        if !self.patch_loses(inputs) {
            return false;
        }
        if !self.due() || self.predicted(inputs as u64) > self.full.saturating_mul(4) {
            return true;
        }
        TRIED.store(inputs as u64, Relaxed);
        false
    }

    /// The most bytes of changed objects a patch of a link of `inputs` bytes
    /// is predicted to finish before a full link would. A patch re-places an
    /// object about eight times slower per byte than a full link links one
    /// (Godot 4.1's editor and LLVM's Debug clang.exe, 2026-12-11), so a
    /// header edit that rebuilds half a large link's objects (Godot's
    /// `node.h` and its unity builds) links in full at once. `None` for
    /// links too small to measure, or with no record. A patch to try leaves
    /// out the fixed cost, which may be recorded wrong.
    pub fn changed_budget(self, inputs: u64) -> Option<u64> {
        if self.full < 100_000 || inputs == 0 {
            return None;
        }
        let base = if self.due() {
            TRIED.fetch_max(1, Relaxed);
            0
        } else {
            self.base
        };
        let budget = u128::from(inputs) * u128::from(self.full.saturating_sub(base)) / (8 * u128::from(self.full));
        u64::try_from(budget).ok()
    }

    /// Whether patches have made a PDB of `len` bytes so large, with records
    /// nothing refers to any more, that a full link is to write it again.
    fn pdb_outgrown(self, len: u64) -> bool {
        len > self.pdb.saturating_mul(3).saturating_add(GROWTH)
    }

    /// A patch of `inputs` changed inputs took `micros`; `tried` is how many
    /// inputs it was predicted to lose with, or 0. One held up counts as no
    /// more than two full links, which leaves a few such links to outweigh.
    fn note(&mut self, inputs: usize, micros: u64, tried: u64) {
        if tried != 0 && micros < self.full {
            // The averages were wrong: such a patch now passes.
            self.base = self.base.min(micros);
            let fits = (self.full - self.base) / tried;
            if self.each() > fits {
                self.per_input = fits.max(1);
            }
            self.retry = RefusalBackoff::default();
            return;
        }
        if tried != 0 {
            self.retry.reject(false, false);
        }
        let micros = if self.full == 0 { micros } else { micros.min(self.full.saturating_mul(2)) };
        if inputs <= 2 {
            self.base = average(self.base, micros);
        } else if inputs >= 4 {
            self.per_input = average(self.per_input, micros.saturating_sub(self.base) / inputs as u64);
        }
    }

    fn stopped(&mut self) {
        if self.retry == RefusalBackoff::default() {
            self.retry.reject(false, true);
        }
        let _ = self.retry.advance();
    }
}

fn average(old: u64, sample: u64) -> u64 {
    if old == 0 { sample } else { (old * 3 + sample) / 4 }
}

/// The checksum field of the PE image at `output`, if it can be read.
pub fn checksum(output: &std::path::Path) -> Option<[u8; 4]> {
    use std::io::{Read, Seek, SeekFrom};
    let mut file = std::fs::File::open(output).ok()?;
    let mut header = [0u8; 512];
    let count = file.read(&mut header).ok()?;
    let pe = u32::from_le_bytes(header.get(60..64)?.try_into().ok()?) as usize;
    let at = pe.checked_add(88)?;
    if at.checked_add(4)? <= count {
        return header[at..at + 4].try_into().ok();
    }
    file.seek(SeekFrom::Start(at as u64)).ok()?;
    let mut bytes = [0u8; 4];
    file.read_exact(&mut bytes).ok()?;
    Some(bytes)
}

/// A full incremental link of this output took `micros`.
pub fn note_full_link(cache: bald_input_cache_state::CacheRead<'_>, micros: u64) {
    Costs { full: micros, pdb: 0, ..Costs::read(cache) }.save(cache);
}

/// Whether the PDB of `len` bytes, about to be patched, is too large for that
/// (`Costs::pdb_outgrown`). The first patch after a full link records it.
pub fn pdb_outgrown(cache: bald_input_cache_state::CacheRead<'_>, len: u64) -> bool {
    let costs = Costs::read(cache);
    if costs.pdb == 0 {
        Costs { pdb: len, ..costs }.save(cache);
        return false;
    }
    costs.pdb_outgrown(len)
}

/// This link runs in full for what its patch was predicted to cost.
pub fn note_stopped(cache: bald_input_cache_state::CacheRead<'_>) {
    let mut costs = Costs::read(cache);
    costs.stopped();
    costs.save(cache);
}

/// A patch of `inputs` changed inputs took `micros`: patches of one or two
/// measure the fixed cost, larger ones the cost of each input beyond it.
pub fn note_patch(cache: bald_input_cache_state::CacheRead<'_>, inputs: usize, micros: u64) {
    let mut costs = Costs::read(cache);
    costs.note(inputs, micros, TRIED.load(Relaxed));
    costs.save(cache);
}

#[cfg(test)]
mod tests {
    #[test]
    #[expect(clippy::disallowed_methods, reason = "test entry point for parallel reads")]
    fn whole_reads_cover_the_last_partial_chunk_and_reject_a_short_file() {
        use std::io::Write;
        // Distinguish the chunks as well as positions within a chunk.
        let bytes: Vec<_> = (0..(3 << 20) + 71).map(|i| (i ^ (i >> 20)) as u8).collect();
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(&bytes).unwrap();
        bald_par::Par::enter(|par| {
            for size in [bytes.len(), 2 << 20, 4079] {
                file.set_len(size as u64).unwrap();
                assert!(super::read_whole(par, &file, size as u64).as_deref() == Some(&bytes[..size]));
                assert!(super::read_whole(par, &file, size as u64 + 1).is_none());
            }
        });
    }

    #[test]
    fn patches_of_many_inputs_lose_to_a_full_link() {
        let costs = super::Costs { full: 800_000, base: 250_000, per_input: 40_000, ..Default::default() };
        assert!(!costs.patch_loses(2) && !costs.patch_loses(13) && costs.patch_loses(14));
        let unknown = super::Costs { per_input: 0, ..costs };
        assert!(!unknown.patch_loses(22) && unknown.patch_loses(23));
        assert!(!super::Costs { full: 99_000, base: 50_000, per_input: 10_000, ..costs }.patch_loses(100));
        assert!(!super::Costs { full: 0, ..costs }.patch_loses(1000));
        // Half of 1 GiB of objects changed: a full link is faster.
        let budget = costs.changed_budget(1 << 30).unwrap();
        assert!(budget > 64 << 20 && budget < 512 << 20, "{budget}");
        assert_eq!(super::Costs { full: 99_000, ..costs }.changed_budget(1 << 30), None);
        assert_eq!(super::average(0, 8), 8);
        assert_eq!(super::average(8, 16), 10);
    }

    /// Whatever the record says, patches that win are soon made again, and
    /// those that lose are tried ever more rarely.
    #[test]
    fn a_patch_held_up_does_not_stop_all_later_ones() {
        use super::RefusalBackoff;
        let healthy = super::Costs { full: 344_000, base: 103_000, ..Default::default() };
        let mut costs = healthy;
        costs.note(1, 60_000_000, 0);
        assert!(!costs.patch_loses(1), "{costs:?}");
        // How many of 200 links of `inputs` each are patches, if each takes
        // `patch`; the tried ones are told apart as `stops_patch` does.
        let run = |mut costs: super::Costs, inputs: usize, patch: u64| {
            let made = |_: &i32| {
                let tried = costs.patch_loses(inputs);
                let made = !tried || costs.due();
                match made {
                    true => costs.note(inputs, patch, if tried { inputs as u64 } else { 0 }),
                    false => costs.stopped(),
                }
                made
            };
            (0..200).filter(made).count()
        };
        for held_up in [
            super::Costs { base: 716_000, ..healthy },
            super::Costs { base: u64::MAX, ..healthy },
            super::Costs { per_input: 500_000, ..healthy },
        ] {
            for inputs in [1, 2, 3, 6] {
                assert!(run(held_up, inputs, 100_000) >= 196, "{held_up:?} {inputs}");
            }
        }
        // A patch that takes twice the full link: 4, 8, 16, 32 and 64 apart.
        let made = run(healthy, 1, 688_000);
        assert!((5..=9).contains(&made), "{made}");
        // No patch is due before one was stopped.
        assert!(!healthy.due() && healthy.retry == RefusalBackoff::default());
        let costs = super::Costs { pdb: 1 << 20, ..healthy };
        assert!(!costs.pdb_outgrown(11 << 20) && costs.pdb_outgrown((11 << 20) + 1));
    }

    #[test]
    fn corrupt_reserve_scales_cannot_overflow_or_disable_growth() {
        let scales = super::parse_scales(".text 0\n.data 4294967295\n.rdata 2147483648\n.pdata 17\n.tls 1\n.CRT 16\n");
        assert_eq!(scales, vec![(b".tls".to_vec(), 1), (b".CRT".to_vec(), 16)]);
        for scale in 1..=16 {
            assert_eq!(super::parse_scales(&format!(".text {scale}"))[0].1, scale);
        }
    }
}
