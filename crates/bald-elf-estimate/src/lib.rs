use bald_args_common::{Input, InputKind};
use bald_performance_policy::estimate::PRODUCTION as ESTIMATE_POLICY;
use bald_pool_policy::PRODUCTION as POOL_POLICY;

/// Rough total size of the link's inputs, for sizing the worker pool, or
/// `None` when there are too many to price without paying for the stats.
///
/// Only the direct paths are stat'd; a `-l` is charged a nominal 2 MB rather
/// than resolved, because resolving it means the library-search probes that
/// `expand_inputs` is about to do anyway. The estimate only has to answer
/// "is this link small", and it errs upward, so a mis-priced `-l` gives the
/// link MORE threads rather than fewer.
#[derive(Clone, Copy)]
pub struct InputEstimate {
    pub bytes: Option<u64>,
    pub prefer_known_len: bool,
    pub two_direct_files: bool,
    pub small_dynamic_link: bool,
}

/// Sizes priced for a single live command. A recorded slot remains bound to
/// the input that was priced, even if a later command would reuse its storage.
///
/// ```compile_fail,E0502
/// use bald_args_common::Input;
/// use bald_elf_estimate::PrimedSizes;
/// fn edit(inputs: &mut [Input<'_>]) {
///     let mut sizes = PrimedSizes::new(inputs);
///     sizes.estimate(false);
///     inputs.swap(0, 1);
///     sizes.price_all();
/// }
/// ```
pub struct PrimedSizes<'a> {
    inputs: &'a [Input<'a>],
    bytes: Vec<u64>,
}

impl<'a> PrimedSizes<'a> {
    pub fn new(inputs: &'a [Input<'a>]) -> Self {
        Self { inputs, bytes: Vec::new() }
    }

    pub fn recorded(&self) -> Option<&Self> {
        (!self.bytes.is_empty()).then_some(self)
    }

    /// Retain the sizes already queried by the one-worker allocator probe.
    /// The returned total stops at the same first threshold crossing.
    pub fn prefix<const LIMIT: usize, const THRESHOLD: u64>(inputs: &'a [Input<'a>]) -> (Self, u64) {
        let mut bytes = Vec::with_capacity(inputs.len().min(LIMIT));
        let mut total = 0u64;
        for input in inputs.iter().take(LIMIT) {
            let size = price(input);
            bytes.push(size);
            total = total.saturating_add(size);
            if total >= THRESHOLD {
                break;
            }
        }
        (Self { inputs, bytes }, total)
    }

    /// The size kept for `inputs[index]`, if these sizes were primed for
    /// `inputs` and priced that one; never stats.
    pub fn priced(&self, inputs: &[Input], index: usize) -> Option<u64> {
        (index < inputs.len() && self.inputs.as_ptr() == inputs.as_ptr())
            .then(|| self.bytes.get(index).copied().filter(|&bytes| bytes != UNPRICED))?
    }

    /// Keep the sampled sizes for the full pass and for later memory policy.
    pub fn estimate(&mut self, allow_archive_rescue: bool) -> InputEstimate {
        estimate_priced(self.inputs, allow_archive_rescue, self.pricing()).0
    }

    /// The worker policy can decide on serial execution after the pool
    /// estimate. Reuse prices in the prefix, including a partial sample.
    pub fn prefix_bytes<const LIMIT: usize, const THRESHOLD: u64>(&mut self) -> u64 {
        let len = self.inputs.len().min(LIMIT);
        // Deferred pool selection can reach this point without an estimate.
        // Reserve its bounded sample once, just as in the initial serial probe.
        self.bytes.reserve_exact(len.saturating_sub(self.bytes.len()));
        let mut price_at = self.pricing();
        let mut total = 0u64;
        for index in 0..len {
            total = total.saturating_add(price_at(index));
            if total >= THRESHOLD {
                break;
            }
        }
        total
    }

    fn pricing(&mut self) -> impl FnMut(usize) -> u64 + '_ {
        let inputs = self.inputs;
        move |index| {
            if self.bytes.len() <= index {
                self.bytes.resize(index + 1, UNPRICED);
            }
            if self.bytes[index] == UNPRICED {
                self.bytes[index] = price(&inputs[index]);
            }
            self.bytes[index]
        }
    }

    /// Finish a partial sample without repricing the slots it covered.
    pub fn price_all(&mut self) -> u64 {
        self.fill();
        self.bytes.iter().copied().fold(0, u64::saturating_add)
    }

    fn fill(&mut self) {
        let inputs = self.inputs;
        // A thread costs more than hundreds of cached stats to create and tear
        // down, so give each at least this many inputs. Chrome-sized command
        // lines still use every worker; a few hundred inputs are priced here.
        // (Three helpers cut a 370-input link's pricing from 1 ms to 0.6, but
        // its expansion and extraction then took 0.4 ms longer: the kernel
        // counts exited threads as runnable for about a millisecond, and the
        // link's worker budget reads the machine's runnable tasks.)
        const INPUTS_PER_WORKER: usize = 512;
        // Below this, pricing on the calling thread is as quick.
        const RESERVOIR_INPUTS: usize = 64;
        const RESERVOIR_HELPERS: usize = 7;
        const MAX_WORKERS: usize = 64;
        let bytes = &mut self.bytes;
        bytes.resize(inputs.len(), UNPRICED);
        // Ask for the CPUs only when there could be helpers: the standard
        // library reads the cgroup's CPU quota files on every call.
        let workers = match inputs.len() / INPUTS_PER_WORKER {
            0 | 1 => 1,
            wanted => wanted.min(MAX_WORKERS).min(bald_execution::threads::width()),
        };
        let chunk = inputs.len().div_ceil(workers);
        let price_chunk = |out: &mut [u64], inputs: &[Input]| {
            for (out, input) in out.iter_mut().zip(inputs) {
                if *out == UNPRICED {
                    *out = price(input);
                }
            }
        };
        if workers == 1 && inputs.len() >= RESERVOIR_INPUTS && bald_thread_reservoir::started() {
            // Threads made ahead of the pool stat a few dozen inputs each and
            // park again: none exits to count as runnable (see above).
            const PART: usize = 32;
            let parts = inputs.len().div_ceil(PART);
            let out = bald_par::Mutex::new(&mut bytes[..]);
            bald_thread_reservoir::run_parts(parts, RESERVOIR_HELPERS, &|part| {
                let range = part * PART..((part + 1) * PART).min(inputs.len());
                let mut priced = [UNPRICED; PART];
                out.with(|bytes| priced[..range.len()].copy_from_slice(&bytes[range.clone()]));
                for (price_slot, input) in priced.iter_mut().zip(&inputs[range.clone()]) {
                    if *price_slot == UNPRICED {
                        *price_slot = price(input);
                    }
                }
                out.with(|bytes| bytes[range.clone()].copy_from_slice(&priced[..range.len()]));
            });
        } else if workers == 1 {
            price_chunk(bytes, inputs);
        } else {
            bald_execution::threads::scope(|scope| {
                let mut tasks = bytes.chunks_mut(chunk).zip(inputs.chunks(chunk));
                let first = tasks.next();
                for (out, inputs) in tasks {
                    scope.spawn(move || price_chunk(out, inputs));
                }
                if let Some((out, inputs)) = first {
                    price_chunk(out, inputs);
                }
            });
        }
    }
}

/// A slot that has not been priced yet. No input is this long.
const UNPRICED: u64 = u64::MAX;

/// Price long commands up front. Short commands keep direct pricing.
pub fn prime_input_sizes<'a>(inputs: &'a [Input<'a>]) -> Option<PrimedSizes<'a>> {
    const MIN_INPUTS: usize = 256;
    (inputs.len() >= MIN_INPUTS).then(|| {
        let mut sizes = PrimedSizes::new(inputs);
        sizes.fill();
        sizes
    })
}

/// Sizes for short-link placement (`bald_jobserver::JobSlots::place`): the
/// fully priced bytes, the sampled estimate and the command input count.
///
/// Small PE links (`pe`) take a fixed route without a sampled estimate, and a
/// sampled prefix scaled to a few hundred objects overstates the rest: price
/// a PE link's command inputs outright ([`short_link_bytes`]), stopping once
/// it is not short.
pub fn placement_sizes(
    inputs: &[Input],
    full: Option<u64>,
    estimate: Option<InputEstimate>,
    pe: bool,
) -> (Option<u64>, Option<u64>, usize) {
    placement_sizes_known(inputs, full, estimate, pe, None)
}

/// [`placement_sizes`], taking a PE link's short-link total as `known` when
/// the caller already has it.
pub fn placement_sizes_known(
    inputs: &[Input],
    full: Option<u64>,
    estimate: Option<InputEstimate>,
    pe: bool,
    known: Option<u64>,
) -> (Option<u64>, Option<u64>, usize) {
    let priced = full.or_else(|| pe.then(|| known.unwrap_or_else(|| short_link_bytes(inputs))));
    (priced, estimate.and_then(|estimate| estimate.bytes), inputs.len())
}

/// The command inputs' total size, pricing them one by one only until it
/// reaches `bald_jobserver::SHORT_LINK_BYTES` (then at least that).
pub fn short_link_bytes(inputs: &[Input]) -> u64 {
    let mut total = 0u64;
    for input in inputs {
        total = total.saturating_add(price(input));
        if total >= bald_jobserver::SHORT_LINK_BYTES {
            break;
        }
    }
    total
}

/// Bound the huge pages of a PE link, which has them already, by what its memory
/// needs and the host has free (`bald_memory_advice::configure`). `known` is the
/// inputs' bytes if already added up.
///
/// Its metadata takes some three times its inputs' bytes: 14 GB for Debug
/// Clang's 5, 47 for Chromium's 18. Unbounded, Chromium's faults compacted
/// fragmented memory 32,000 times, the kernel taking half the link's CPU: 20 s,
/// against 8.8 bounded.
pub fn bound_pe_huge_pages(par: &bald_par::Par, inputs: &[Input<'_>], known: Option<u64>) {
    use rayon::iter::ParallelIterator as _;
    /// The metadata of fewer bytes fills too few huge pages to compact
    /// memory for: not worth reading what is free.
    const FEW: u64 = 4 << 20;
    if cfg!(target_os = "linux") {
        let bytes = known.unwrap_or_else(|| par.iter(inputs).map(price).sum());
        // `configure` takes half of what it is given for the metadata, and bounds
        // advice once that passes a quarter of the free huge pages. Given the
        // full need, it bounded Godot's 5 GB with 8.5 GB free: 4% slower.
        if bytes >= FEW {
            bald_memory_advice::configure(bytes.saturating_mul(3));
        }
    }
}

/// Back a one-shot Mach-O link's heap with huge pages if its inputs fill
/// enough of them, and return their [`short_link_bytes`]. On the EPYC, Clang's link fell from 966 to
/// 792 ms on one worker and from 156 to 130 on every CPU, and one of 6 MB of
/// objects from 18.5 to 14.6 ms on one worker but not on four. Of 2 KB, it
/// rose from 3.6 to 5.2 ms: zeroing the pages costs more than the faults.
pub fn macho_huge_pages(inputs: &[Input], workers: Option<usize>) -> u64 {
    let bytes = short_link_bytes(inputs);
    let least = if workers == Some(1) { 4 << 20 } else { 16 << 20 };
    if cfg!(target_os = "linux") && bytes >= least {
        bald_memory_advice::allow_thp_for_link();
        // As for PE. `short_link_bytes` stops counting at 256 MiB, but the
        // allocator also stops taking huge pages when few are left.
        bald_memory_advice::configure(bytes.saturating_mul(3));
        bald_memory_advice::process_heap::advise();
        bald_bumpalloc::prefer_huge_pages();
    }
    bytes
}

/// Whether the command inputs reach [`bald_jobserver::SHORT_LINK_BYTES`]. Of
/// many inputs this prices every nth, at most 512: 8,000 took 9 ms.
pub fn is_large_link(inputs: &[Input]) -> bool {
    reaches(inputs, bald_jobserver::SHORT_LINK_BYTES)
}

/// [`is_large_link`] for `bytes`.
pub fn reaches(inputs: &[Input], bytes: u64) -> bool {
    let step = inputs.len().div_ceil(512).max(1);
    let mut total = 0u64;
    inputs.iter().step_by(step).any(|input| {
        total = total.saturating_add(price(input).saturating_mul(step as u64));
        total >= bytes
    })
}

/// The size of `input`, from `primed` when it priced this input.
pub fn input_size_estimate(primed: Option<&PrimedSizes>, input: &Input) -> u64 {
    if let Some(primed) = primed {
        let offset = (input as *const Input as usize).wrapping_sub(primed.inputs.as_ptr() as usize);
        let index = offset / std::mem::size_of::<Input>();
        if offset.is_multiple_of(std::mem::size_of::<Input>())
            && let Some(&bytes) = primed.bytes.get(index)
            && bytes != UNPRICED
        {
            return bytes;
        }
    }
    price(input)
}

/// A file's length, following links. On Windows from its directory entry,
/// without opening it: opening each of CPython's 255 inputs to price them
/// took 4 ms of a 90 ms link.
fn file_len(path: &std::path::Path) -> std::io::Result<u64> {
    #[cfg(windows)]
    match bald_input_name::windows_entry(path) {
        Ok(entry) if entry.is_plain_file() => return Ok(entry.len),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Err(error),
        _ => {}
    }
    std::fs::metadata(path).map(|metadata| metadata.len())
}

fn library_search(input: &Input) -> bool {
    matches!(input.kind, InputKind::Lib(_) | InputKind::Framework(_))
}

/// Remove the nominal charge for library searches from a full
/// estimate. A `-l` may impose search work without that much file data.
pub fn priced_file_bytes(inputs: &[Input], total: u64) -> u64 {
    let searches = inputs.iter().filter(|input| library_search(input)).count();
    total.saturating_sub((searches as u64).saturating_mul(ESTIMATE_POLICY.nominal_library_bytes()))
}

fn price(input: &Input) -> u64 {
    match &input.kind {
        InputKind::File(path) => {
            file_len(std::path::Path::new(path.as_ref())).unwrap_or_else(|_| ESTIMATE_POLICY.nominal_library_bytes())
        }
        InputKind::NativeFile(path) => file_len(path).unwrap_or_else(|_| ESTIMATE_POLICY.nominal_library_bytes()),
        InputKind::ScriptFile(file) => file_len(&file.path).unwrap_or_else(|_| ESTIMATE_POLICY.nominal_library_bytes()),
        InputKind::Lib(_) | InputKind::Framework(_) => ESTIMATE_POLICY.nominal_library_bytes(),
    }
}

pub fn archive_rescue_estimate(
    inputs: usize,
    current_bytes: u64,
    prefix_raw_bytes: u64,
    head_bytes: u64,
    head_inputs: usize,
    mut price_input: impl FnMut(usize) -> u64,
) -> Option<u64> {
    // The rescue sits behind the complete production table. In particular,
    // it must not turn the measured moderate 4 -> 8 band into 4 -> 12.
    if POOL_POLICY.declines_archive_rescue(bald_pool_policy::Workload {
        command_inputs: inputs,
        estimated_bytes: Some(current_bytes),
    }) || !ESTIMATE_POLICY.archive_rescue_candidate(inputs, head_bytes, head_inputs)
    {
        return None;
    }

    // At 64 inputs or fewer the first and last 32 cover the whole command;
    // use the already-priced raw total so overlapping inputs are not counted
    // twice. Longer commands need at most 32 additional tail metadata probes.
    let endpoint_inputs = ESTIMATE_POLICY.endpoint_inputs();
    let endpoint_bytes = if ESTIMATE_POLICY.endpoints_cover_command(inputs) {
        prefix_raw_bytes
    } else {
        (inputs - endpoint_inputs..inputs).fold(head_bytes, |total, index| total.saturating_add(price_input(index)))
    };
    POOL_POLICY.is_byte_large(endpoint_bytes).then_some(endpoint_bytes)
}

/// Whether a path names a shared library: `libfoo.so` or `libfoo.so.1.2`.
/// Every input passes through here, so objects and archives leave on their
/// last two bytes before any scan of the path.
#[inline]
fn names_shared_library(path: &str) -> bool {
    let bytes = path.as_bytes();
    if bytes.ends_with(b".o") || bytes.ends_with(b".a") {
        return false;
    }
    if bytes.ends_with(b".so") {
        return true;
    }
    // A versioned name, `libz.so.1.3`: look only within the file name.
    let name = bytes.iter().rposition(|&b| b == b'/').map_or(bytes, |slash| &bytes[slash + 1..]);
    name.windows(4).any(|window| window == b".so.")
}

/// A direct input that is object work: a file that is not a shared library.
fn object_file(input: &Input) -> bool {
    match &input.kind {
        InputKind::File(path) => !names_shared_library(path),
        InputKind::ScriptFile(file) => file.path.to_str().is_some_and(|path| !names_shared_library(path)),
        InputKind::NativeFile(_) | InputKind::Lib(_) | InputKind::Framework(_) => false,
    }
}

fn small_dynamic_inputs(inputs: &[Input]) -> bool {
    let (mut direct_files, mut dynamic_libraries) = (0usize, 0usize);
    for input in inputs {
        let library = match &input.kind {
            InputKind::Lib(_) | InputKind::Framework(_) => true,
            InputKind::File(path) if names_shared_library(path) => true,
            InputKind::ScriptFile(file) if file.path.to_str().is_some_and(names_shared_library) => true,
            InputKind::File(_) | InputKind::NativeFile(_) | InputKind::ScriptFile(_) => {
                direct_files += 1;
                false
            }
        };
        if library && !input.link_static && !input.whole_archive {
            dynamic_libraries += 1;
        }
    }
    ESTIMATE_POLICY.small_dynamic_input_counts(inputs.len(), direct_files, dynamic_libraries)
}

pub fn input_bytes_estimate(inputs: &[Input]) -> InputEstimate {
    input_bytes_estimate_with_sizes(inputs, false, None)
}

/// Reuse any sizes measured for this command before the relink check.
/// These prices choose performance policies only.
pub fn input_bytes_estimate_with_sizes(
    inputs: &[Input],
    allow_archive_rescue: bool,
    primed: Option<&PrimedSizes>,
) -> InputEstimate {
    estimate_for_placement(inputs, allow_archive_rescue, primed).0
}

// A fixed-width pool can benefit from sharing a cache past the point
// where automatic sizing would have added workers. The benefit tapered
// off above 100 MiB of object files on the Pomar runs.
const CACHE_DIRECT_BYTES: u64 = 128 << 20;

/// The part of a dynamic link left to check for fixed-pool placement.
pub struct CacheCandidate<'a> {
    remaining: &'a [Input<'a>],
    direct: u64,
}

impl CacheCandidate<'_> {
    /// Finish the estimate only after the CPU and jobserver checks.
    /// The files already priced for sizing are never probed again here.
    pub fn fits(self, primed: Option<&PrimedSizes>) -> bool {
        let mut bytes = self.direct;
        for input in self.remaining.iter().filter(|input| !library_search(input)) {
            bytes = bytes.saturating_add(input_size_estimate(primed, input));
            if bytes >= CACHE_DIRECT_BYTES {
                return false;
            }
        }
        true
    }
}

/// Keep the same sizing decision when it stops before the last input.
/// The optional cache check excludes the nominal cost of library searches.
pub fn estimate_for_placement<'a>(
    inputs: &'a [Input<'a>],
    allow_archive_rescue: bool,
    primed: Option<&PrimedSizes>,
) -> (InputEstimate, Option<CacheCandidate<'a>>) {
    estimate_priced(inputs, allow_archive_rescue, |index| input_size_estimate(primed, &inputs[index]))
}

// GNU thin archives end with a run of 60-byte member headers. Require
// at least 256 external members, then count up to 4,096. A long symbol
// or name table by itself says nothing about the external data.
const HEADER_BYTES: usize = 60;
const THIN_SAMPLE: usize = 256 * HEADER_BYTES;
const MAX_TAIL: usize = 4096 * HEADER_BYTES;

fn thin_member_bytes(input: &Input<'_>) -> Option<u64> {
    use std::io::{Read as _, Seek as _, SeekFrom};
    let path = match &input.kind {
        InputKind::File(path) => std::path::Path::new(path.as_ref()),
        InputKind::NativeFile(path) => path.as_path(),
        InputKind::ScriptFile(file) => file.path.as_path(),
        InputKind::Lib(_) | InputKind::Framework(_) => return None,
    };
    let metadata = path.metadata().ok()?;
    if !metadata.is_file() {
        return None;
    }
    let mut file = std::fs::File::open(path).ok()?;
    let mut magic = [0; bald_ar::THIN_MAGIC.len()];
    file.read_exact(&mut magic).ok()?;
    if magic != bald_ar::THIN_MAGIC {
        return None;
    }
    let available = metadata.len().checked_sub(magic.len() as u64)?;
    let len = available.min(MAX_TAIL as u64) as usize;
    if len < THIN_SAMPLE {
        return None;
    }
    file.seek(SeekFrom::End(-(len as i64))).ok()?;
    let mut tail = vec![0; len];
    file.read_exact(&mut tail).ok()?;
    let mut bytes = 0u64;
    let mut matched = 0;
    // The inline tables before the members have arbitrary lengths. Work
    // backwards so a partial table at the start cannot shift the headers.
    for raw in tail.rchunks_exact(HEADER_BYTES) {
        let Ok(header) = bald_ar::Header::at(raw, 0) else { break };
        if !matches!(header.name_field(), [b'/', b'0'..=b'9', ..]) {
            break;
        }
        let Some(size) = bald_ar::decimal_field(header.size_field()) else { break };
        bytes += size as u64;
        matched += HEADER_BYTES;
    }
    (matched >= THIN_SAMPLE).then_some(bytes)
}

fn estimate_priced<'a>(
    inputs: &'a [Input<'a>],
    allow_archive_rescue: bool,
    mut price_at: impl FnMut(usize) -> u64,
) -> (InputEstimate, Option<CacheCandidate<'a>>) {
    // Estimate bytes as well as input count: a few archives may expand into
    // substantial parallel work. Stop once the policy threshold is decided
    // or the stat budget is exhausted.
    let two_direct_files = inputs.len() == 2
        && matches!(inputs[0].kind, InputKind::File(_) | InputKind::ScriptFile(_))
        && matches!(inputs[1].kind, InputKind::File(_) | InputKind::ScriptFile(_));
    // A compiler-driver link can name a handful of tiny objects followed by
    // many dynamic libraries. Each unresolved `-l` is priced at 2 MiB as a
    // search-cost proxy, not object work, so such a link could look
    // byte-large and take every core. Count the ordinary dynamic-library
    // references (a shared library named by path is one too; static and
    // whole-archive ones are object work) to recognize it once the real
    // file bytes are known.
    let dynamic = ESTIMATE_POLICY.may_be_small_dynamic(inputs.len()) && small_dynamic_inputs(inputs);
    let mut small_dynamic_link = dynamic;
    // The existing tiny-link rule already covers fully priced small
    // links. For larger candidates count every named file, including
    // native paths, and bound a follow-up by the same metadata budget.
    let finish = |estimate: InputEstimate, priced, raw_bytes| {
        if !dynamic || estimate.small_dynamic_link || inputs.len() > ESTIMATE_POLICY.max_stats() {
            return (estimate, None);
        }
        let (prefix, remaining) = inputs.split_at(priced);
        let direct = priced_file_bytes(prefix, raw_bytes);
        (estimate, (direct < CACHE_DIRECT_BYTES).then_some(CacheCandidate { remaining, direct }))
    };
    let mut direct_file_bytes = 0u64;
    let mut total = 0u64;
    let mut head_bytes = 0u64;
    let mut priced = 0usize;
    let mut whole = None;
    for (index, input) in inputs.iter().enumerate() {
        let bytes = price_at(index);
        if input.whole_archive
            && !input.binary
            && bytes >= (THIN_SAMPLE + bald_ar::THIN_MAGIC.len()) as u64
            && whole.is_none()
            && matches!(input.kind, InputKind::File(_) | InputKind::NativeFile(_) | InputKind::ScriptFile(_))
        {
            whole = Some(input);
        }
        if small_dynamic_link && object_file(input) {
            direct_file_bytes = direct_file_bytes.saturating_add(bytes);
            if !ESTIMATE_POLICY.small_dynamic_direct_bytes(direct_file_bytes) {
                small_dynamic_link = false;
            }
        }
        total = total.saturating_add(bytes);
        if priced < ESTIMATE_POLICY.endpoint_inputs() {
            head_bytes = head_bytes.saturating_add(bytes);
        }
        priced += 1;
        // Decided — the byte-large SMT class cannot be undone by any
        // remaining input, so further metadata probes cannot affect sizing.
        if POOL_POLICY.is_byte_large(total) && !small_dynamic_link {
            let estimate = InputEstimate {
                bytes: Some(total),
                prefer_known_len: bald_performance_policy::input::PRODUCTION.prefer_known_lengths(total, priced),
                two_direct_files,
                small_dynamic_link: false,
            };
            return finish(estimate, priced, total);
        }
        if priced == ESTIMATE_POLICY.max_stats() && !small_dynamic_link {
            break;
        }
    }
    // Stopped at the cap without deciding: scale the sample to the whole list
    // rather than report a total that is missing most of the inputs.
    let prefix_raw_bytes = total;
    let prefer_known_len = bald_performance_policy::input::PRODUCTION.prefer_known_lengths(total, priced);
    if priced > 0 && priced < inputs.len() {
        total = total / priced as u64 * inputs.len() as u64;
    }
    if allow_archive_rescue
        && let Some(endpoint_bytes) = archive_rescue_estimate(
            inputs.len(),
            total,
            prefix_raw_bytes,
            head_bytes,
            priced.min(ESTIMATE_POLICY.endpoint_inputs()),
            price_at,
        )
    {
        total = endpoint_bytes;
    }
    // A whole thin archive opens and decodes its members during
    // expansion, before the pool can normally grow to handle them.
    // Leave primed lengths unchanged and all diagnostics to the loader.
    if allow_archive_rescue
        && POOL_POLICY.is_small_link(total)
        && let Some(bytes) = whole.and_then(thin_member_bytes)
    {
        total = total.saturating_add(bytes);
    }
    let estimate = InputEstimate {
        bytes: Some(total),
        prefer_known_len,
        two_direct_files,
        small_dynamic_link: small_dynamic_link && priced == inputs.len(),
    };
    finish(estimate, priced, prefix_raw_bytes)
}

#[cfg(test)]
mod tests {
    use super::{ESTIMATE_POLICY, names_shared_library, placement_sizes, placement_sizes_known};
    use bald_args_common::{Input, InputKind};

    fn missing_input(name: &str) -> Input<'static> {
        Input {
            kind: InputKind::File(format!("missing-bald-input-{name}.obj").into()),
            direct: true,
            script_applied: false,
            as_needed: false,
            copy_needed: false,
            whole_archive: false,
            weak: false,
            lazy: false,
            binary: false,
            link_static: false,
            group: 0,
        }
    }

    fn driver_inputs(files: usize, libraries: usize) -> Vec<Input<'static>> {
        (0..files + libraries)
            .map(|index| {
                let mut input = missing_input("driver");
                if index >= files {
                    input.kind = InputKind::Lib("m".into());
                }
                input
            })
            .collect()
    }

    #[test]
    fn cache_check_only_prices_the_remaining_direct_files() {
        let mut inputs = driver_inputs(6, 4);
        inputs[5].kind = InputKind::NativeFile("native".into());
        let head = 24 << 20;
        let left = super::CACHE_DIRECT_BYTES - head;
        for (last, fits) in [(left - 1, true), (left, false), (u64::MAX - 1, false)] {
            let mut visits = Vec::new();
            let (estimate, candidate) = super::estimate_priced(&inputs, false, |i| {
                visits.push(i);
                head
            });
            assert_eq!(visits, [0]);
            assert_eq!(estimate.bytes, Some(head));
            assert!(!estimate.small_dynamic_link);
            // A second price for the head or any library would exceed the limit.
            let mut sizes = super::PrimedSizes::new(&inputs);
            sizes.bytes = vec![head, 0, 0, 0, 0, last, head, head, head, head];
            assert_eq!(candidate.unwrap().fits(Some(&sizes)), fits);
        }
    }

    #[test]
    fn cache_check_counts_named_files_but_not_library_searches_in_the_prefix() {
        let mut inputs = driver_inputs(6, 4);
        inputs.swap(0, 6);
        inputs[2].kind = InputKind::NativeFile("native".into());
        let nominal = ESTIMATE_POLICY.nominal_library_bytes();
        let head = 4 << 20;
        for (total, fits) in [(super::CACHE_DIRECT_BYTES - 1, true), (super::CACHE_DIRECT_BYTES, false)] {
            let prices = [nominal, head, total - head];
            let (estimate, candidate) = super::estimate_priced(&inputs, false, |i| prices[i]);
            assert_eq!(estimate.bytes, Some(total + nominal));
            assert_eq!(candidate.is_some(), fits);
        }
    }

    #[test]
    fn cache_candidates_respect_shape_and_metadata_budget_without_changing_sizing() {
        let cap = ESTIMATE_POLICY.max_stats();
        for (files, libs, eligible) in [(5, 4, false), (7, 3, false), (cap - 4, 4, true), (cap - 3, 4, false)] {
            let inputs = driver_inputs(files, libs);
            let (_, candidate) = super::estimate_priced(&inputs, false, |_| 24 << 20);
            assert_eq!(candidate.is_some(), eligible);
        }
        let inputs = driver_inputs(6, 4);
        for (head, tiny, eligible) in
            [(1 << 20, true, false), (5 << 20, false, true), (super::CACHE_DIRECT_BYTES, false, false)]
        {
            let (estimate, candidate) = super::estimate_priced(&inputs, false, |i| if i == 0 { head } else { 0 });
            assert_eq!(estimate.small_dynamic_link, tiny);
            assert_eq!(candidate.is_some(), eligible);
        }
    }

    #[test]
    fn priced_file_bytes_exclude_only_search_charges() {
        let mut lib = missing_input("lib");
        lib.kind = InputKind::Lib("m".into());
        let mut framework = missing_input("framework");
        framework.kind = InputKind::Framework("Core".into());
        let inputs = [missing_input("obj"), lib, framework];
        let price = ESTIMATE_POLICY.nominal_library_bytes();
        assert_eq!(super::priced_file_bytes(&inputs, 123 + 2 * price), 123);
        assert_eq!(super::priced_file_bytes(&inputs[..1], 2 * price), 2 * price);
        assert_eq!(super::priced_file_bytes(&inputs, 0), 0);
    }

    #[test]
    fn only_a_large_whole_thin_archive_lifts_the_automatic_pool_estimate() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("archive");
        let mut input = missing_input("thin");
        input.kind = InputKind::NativeFile(path.clone());
        input.whole_archive = true;
        let estimate = |input: &Input<'_>, automatic| {
            let inputs = [input.clone()];
            let (mut sizes, raw) = super::PrimedSizes::prefix::<1, { u64::MAX }>(&inputs);
            let estimate = sizes.estimate(automatic);
            assert_eq!(sizes.priced(&inputs, 0), Some(raw));
            assert_eq!(sizes.price_all(), raw);
            estimate.bytes.unwrap()
        };
        const COUNT: usize = super::THIN_SAMPLE / super::HEADER_BYTES;
        let mut data = bald_ar::THIN_MAGIC.to_vec();
        let mut external = 0u64;
        for i in 0..COUNT {
            let size = (128 << 10) + i;
            let header = format!("{:<48}{size:<10}`\n", format!("/{i}"));
            assert_eq!(header.len(), super::HEADER_BYTES);
            data.extend_from_slice(header.as_bytes());
            external += size as u64;
        }
        let raw = data.len() as u64;
        std::fs::write(&path, &data).unwrap();
        assert_eq!(estimate(&input, true), raw + external);
        assert_eq!(estimate(&input, false), raw);
        input.whole_archive = false;
        assert_eq!(estimate(&input, true), raw);
        input.whole_archive = true;
        input.kind = InputKind::File(path.to_str().unwrap().to_owned().into());
        assert_eq!(estimate(&input, true), raw + external);
        input.binary = true;
        assert_eq!(estimate(&input, true), raw);
        input.binary = false;
        std::fs::write(&path, &data[..data.len() - 1]).unwrap();
        assert_eq!(estimate(&input, true), raw - 1);
        // Reject malformed size fields, inline tables and regular archives.
        let first = bald_ar::THIN_MAGIC.len();
        for (at, byte) in [(first + 48, b'x'), (first + 1, b'/')] {
            let mut changed = data.clone();
            changed[at] = byte;
            std::fs::write(&path, &changed).unwrap();
            assert_eq!(estimate(&input, true), raw);
        }
        data[..first].copy_from_slice(bald_ar::ARCHIVE_MAGIC);
        std::fs::write(&path, &data).unwrap();
        assert_eq!(estimate(&input, true), raw);
    }

    #[test]
    fn thin_archive_size_counts_a_bounded_run_from_the_end() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("archive");
        let mut input = missing_input("thin");
        input.kind = InputKind::NativeFile(path.clone());
        input.whole_archive = true;
        let header = |name: &str, size: usize| format!("{name:<48}{size:<10}`\n");
        let mut data = bald_ar::THIN_MAGIC.to_vec();
        // Even a valid-looking header before the name table is not a member.
        data.extend_from_slice(header("/9", 999999).as_bytes());
        data.extend_from_slice(header("//", 6).as_bytes());
        data.extend_from_slice(b"file/\n");
        let start = data.len();
        let limit = super::MAX_TAIL / super::HEADER_BYTES;
        for i in 1..=limit + 1 {
            data.extend_from_slice(header("/0", i).as_bytes());
        }
        for count in [255, 257, 2809, limit, limit + 1] {
            let len = start + count * super::HEADER_BYTES;
            std::fs::write(&path, &data[..len]).unwrap();
            let expected = (count >= 256).then(|| (1..=count as u64).rev().take(limit).sum());
            assert_eq!(super::thin_member_bytes(&input), expected);
        }
    }

    #[test]
    fn inputs_reach_a_size_as_their_sample_does() {
        const NOMINAL: u64 = ESTIMATE_POLICY.nominal_library_bytes();
        for count in [0u64, 1, 300, 1500] {
            let inputs: Vec<_> = (0..count).map(|index| missing_input(&format!("reach-{index}"))).collect();
            // Every third of the longest list is priced, for three.
            let total = count * NOMINAL;
            assert_eq!(super::reaches(&inputs, total), count != 0, "{count}");
            assert!(!super::reaches(&inputs, total + 1), "{count}");
        }
    }

    #[test]
    fn full_pricing_keeps_what_the_sample_priced() {
        const NOMINAL: u64 = ESTIMATE_POLICY.nominal_library_bytes();
        let inputs: Vec<_> = (0..300).map(|index| missing_input(&format!("full-{index}"))).collect();
        let (mut sample, _) = super::PrimedSizes::prefix::<4, { u64::MAX }>(&inputs);
        sample.bytes[1] = 7;
        assert_eq!(sample.price_all(), 299 * NOMINAL + 7);
        let primed = sample;
        assert_eq!(primed.bytes.len(), inputs.len());
        assert_eq!(primed.bytes[1], 7);
        assert!(primed.bytes.iter().enumerate().all(|(index, &bytes)| index == 1 || bytes == NOMINAL));
        assert_eq!(primed.priced(&inputs, 1), Some(7));
        assert_eq!(primed.priced(&inputs[..1], 1), None);
        assert_eq!(primed.priced(&inputs, inputs.len()), None);
        assert_eq!(primed.priced(&inputs[1..], 0), None);
        // A separate command cannot use the first one's cached prices.
        let other = inputs.clone();
        assert_eq!(primed.priced(&other, 1), None);
        assert_eq!(super::input_size_estimate(Some(&primed), &other[1]), NOMINAL);
        let mut short = super::PrimedSizes::new(&inputs[..8]);
        assert_eq!(short.price_all(), 8 * NOMINAL);
        assert!(super::prime_input_sizes(&inputs[..8]).is_none());
    }

    #[test]
    fn late_serial_advice_keeps_the_sample_and_stops_at_the_same_threshold() {
        let inputs = [missing_input("first"), missing_input("second"), missing_input("third")];
        let nominal = ESTIMATE_POLICY.nominal_library_bytes();
        let mut sizes = super::PrimedSizes::new(&inputs);
        assert!(sizes.recorded().is_none());
        assert_eq!(sizes.estimate(false).bytes, Some(3 * nominal));
        sizes.bytes[0] = 7;
        assert_eq!(sizes.prefix_bytes::<64, 7>(), 7);
        assert_eq!(sizes.prefix_bytes::<2, { u64::MAX }>(), 7 + nominal);
        assert_eq!(sizes.price_all(), 7 + 2 * nominal);

        let mut deferred = super::PrimedSizes::new(&inputs);
        assert_eq!(deferred.prefix_bytes::<3, 1>(), nominal);
        assert_eq!(deferred.bytes, [nominal]);
        deferred.bytes[0] = 7;
        assert_eq!(deferred.prefix_bytes::<2, { u64::MAX }>(), 7 + nominal);
        assert_eq!(deferred.bytes, [7, nominal]);
    }

    #[test]
    fn retained_sample_stops_at_the_threshold_and_only_prices_its_input_slice() {
        const NOMINAL: u64 = ESTIMATE_POLICY.nominal_library_bytes();
        let nominal = NOMINAL;
        let inputs = [missing_input("first"), missing_input("second"), missing_input("third")];
        let (mut sample, total) = super::PrimedSizes::prefix::<3, { NOMINAL + 1 }>(&inputs);
        assert_eq!(total, 2 * nominal);
        assert_eq!(sample.bytes, [nominal; 2]);
        sample.bytes[1] = 7;
        assert_eq!(super::input_size_estimate(Some(&sample), &inputs[1]), 7);
        assert_eq!(super::input_size_estimate(Some(&sample), &inputs[2]), nominal);
        assert_eq!(super::input_size_estimate(Some(&sample), &inputs[1].clone()), nominal);
        let estimate = super::input_bytes_estimate_with_sizes(&inputs, false, Some(&sample));
        assert_eq!(estimate.bytes, Some(2 * nominal + 7));
    }

    #[test]
    fn pe_placement_prices_inputs_until_a_link_is_not_short() {
        let few: Vec<_> = (0..3).map(|i| missing_input(&i.to_string())).collect();
        let nominal = ESTIMATE_POLICY.nominal_library_bytes();
        assert_eq!(placement_sizes(&few, None, None, false), (None, None, 3));
        assert_eq!(placement_sizes(&few, Some(7), None, true), (Some(7), None, 3));
        assert_eq!(placement_sizes_known(&few, None, None, true, Some(9)), (Some(9), None, 3));
        assert_eq!(placement_sizes(&few, None, None, true), (Some(3 * nominal), None, 3));
        // Pricing stops at the first input past the short-link bound.
        let many: Vec<_> = (0..10_000).map(|i| missing_input(&i.to_string())).collect();
        let (priced, _, _) = placement_sizes(&many, None, None, true);
        let priced = priced.unwrap();
        assert!((bald_jobserver::SHORT_LINK_BYTES..bald_jobserver::SHORT_LINK_BYTES + nominal).contains(&priced));
    }

    #[test]
    fn shared_libraries_named_by_path_are_recognized() {
        for path in ["libbig.so", "/usr/lib/libc.so.6", "dir/libz.so.1.3.1"] {
            assert!(names_shared_library(path), "{path}");
        }
        for path in ["main.o", "libfoo.a", "/tmp/x.so.d/main.o", "crtbeginS.o", "notes.sol"] {
            assert!(!names_shared_library(path), "{path}");
        }
    }
}
