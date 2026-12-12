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

/// Sizes priced once for one link's command-line inputs, keyed by the
/// address range of that input slice. Large links consult the size of every
/// input several times during startup routing. The link owns it: a later
/// link's inputs may reuse the same addresses.
pub struct PrimedSizes {
    start: usize,
    bytes: Vec<u64>,
}

impl PrimedSizes {
    /// Retain the sizes already queried by the one-worker allocator probe.
    /// The returned total stops at the same first threshold crossing.
    pub fn prefix<const LIMIT: usize, const THRESHOLD: u64>(inputs: &[Input]) -> (Self, u64) {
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
        (Self { start: inputs.as_ptr() as usize, bytes }, total)
    }

    /// The size kept for `inputs[index]`, if these sizes were primed for
    /// `inputs` and priced that one; never stats.
    pub fn priced(&self, inputs: &[Input], index: usize) -> Option<u64> {
        (index < inputs.len() && self.start == inputs.as_ptr() as usize)
            .then(|| self.bytes.get(index).copied().filter(|&bytes| bytes != UNPRICED))?
    }

    /// Bind the pricing operation once, before any cached slot can be read.
    fn pricing<'a>(&'a mut self, inputs: &'a [Input]) -> impl FnMut(usize) -> u64 + 'a {
        let start = inputs.as_ptr() as usize;
        if self.start != start {
            self.bytes.clear();
            self.start = start;
        }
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
}

/// A slot [`PrimedSizes::pricing`] has not priced yet. No input is this long.
const UNPRICED: u64 = u64::MAX;

/// Price every input of a long command line once, in parallel, so later
/// `input_size_estimate` calls on the same slice need no stat. Short command
/// lines keep direct pricing: `None`.
pub fn prime_input_sizes(inputs: &[Input]) -> Option<PrimedSizes> {
    const MIN_INPUTS: usize = 256;
    let mut primed = None;
    if inputs.len() >= MIN_INPUTS {
        prime_remaining_sizes(inputs, &mut primed);
    }
    primed
}

/// Price every input not yet priced, keeping the sizes `primed` already
/// holds for `inputs`: a Firedancer test's sampled estimate had priced 100
/// of its 370 inputs. Long command lines are priced in parallel.
pub fn prime_remaining_sizes(inputs: &[Input], primed: &mut Option<PrimedSizes>) {
    // A thread costs more than hundreds of cached stats to create and tear
    // down, so give each at least this many inputs. Chrome-sized command
    // lines still use every worker; a few hundred inputs are priced here.
    // (Three helpers cut a 370-input link's pricing from 1 ms to 0.6, but
    // its expansion and extraction then took 0.4 ms longer: the kernel
    // counts exited threads as runnable for about a millisecond, and the
    // link's worker budget reads the machine's runnable tasks.)
    const INPUTS_PER_WORKER: usize = 512;
    const MAX_WORKERS: usize = 64;
    let start = inputs.as_ptr() as usize;
    let mut bytes = primed.take().filter(|primed| primed.start == start).map_or_else(Vec::new, |primed| primed.bytes);
    bytes.resize(inputs.len(), UNPRICED);
    // Ask for the CPUs only when there could be helpers: the standard
    // library reads the cgroup's CPU quota files on every call.
    let workers = match inputs.len() / INPUTS_PER_WORKER {
        0 | 1 => 1,
        wanted => wanted.min(MAX_WORKERS.min(std::thread::available_parallelism().map_or(1, usize::from))),
    };
    let chunk = inputs.len().div_ceil(workers);
    let price_chunk = |out: &mut [u64], inputs: &[Input]| {
        for (out, input) in out.iter_mut().zip(inputs) {
            if *out == UNPRICED {
                *out = price(input);
            }
        }
    };
    if workers == 1 {
        price_chunk(&mut bytes, inputs);
    } else {
        bald_execution::threads::scope(|scope| {
            for (out, inputs) in bytes.chunks_mut(chunk).zip(inputs.chunks(chunk)) {
                scope.spawn(move || price_chunk(out, inputs));
            }
        });
    }
    *primed = Some(PrimedSizes { start, bytes });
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

/// The size of `input`, from `primed` when it priced this input.
pub fn input_size_estimate(primed: Option<&PrimedSizes>, input: &Input) -> u64 {
    if let Some(primed) = primed {
        let offset = (input as *const Input as usize).wrapping_sub(primed.start);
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
    estimate_priced(inputs, allow_archive_rescue, |index| input_size_estimate(primed, &inputs[index]))
}

/// [`input_bytes_estimate_with_sizes`], keeping every size it prices in
/// `sizes` (created for `inputs` when `None`) for later routing decisions.
pub fn input_bytes_estimate_recording(
    inputs: &[Input],
    allow_archive_rescue: bool,
    sizes: &mut Option<PrimedSizes>,
) -> InputEstimate {
    let sizes = sizes.get_or_insert_with(|| PrimedSizes { start: inputs.as_ptr() as usize, bytes: Vec::new() });
    estimate_priced(inputs, allow_archive_rescue, sizes.pricing(inputs))
}

fn estimate_priced(
    inputs: &[Input],
    allow_archive_rescue: bool,
    mut price_at: impl FnMut(usize) -> u64,
) -> InputEstimate {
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
    let mut small_dynamic_link = ESTIMATE_POLICY.may_be_small_dynamic(inputs.len()) && small_dynamic_inputs(inputs);
    let mut direct_file_bytes = 0u64;
    let mut total = 0u64;
    let mut head_bytes = 0u64;
    let mut priced = 0usize;
    for (index, input) in inputs.iter().enumerate() {
        let bytes = price_at(index);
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
            return InputEstimate {
                bytes: Some(total),
                prefer_known_len: bald_performance_policy::input::PRODUCTION.prefer_known_lengths(total, priced),
                two_direct_files,
                small_dynamic_link: false,
            };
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
    InputEstimate {
        bytes: Some(total),
        prefer_known_len,
        two_direct_files,
        small_dynamic_link: small_dynamic_link && priced == inputs.len(),
    }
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

    #[test]
    fn full_pricing_keeps_what_the_sample_priced() {
        const NOMINAL: u64 = ESTIMATE_POLICY.nominal_library_bytes();
        let inputs: Vec<_> = (0..300).map(|index| missing_input(&format!("full-{index}"))).collect();
        let (mut sample, _) = super::PrimedSizes::prefix::<4, { u64::MAX }>(&inputs);
        sample.bytes[1] = 7;
        let mut primed = Some(sample);
        super::prime_remaining_sizes(&inputs, &mut primed);
        let primed = primed.unwrap();
        assert_eq!(primed.bytes.len(), inputs.len());
        assert_eq!(primed.bytes[1], 7);
        assert!(primed.bytes.iter().enumerate().all(|(index, &bytes)| index == 1 || bytes == NOMINAL));
        assert_eq!(primed.priced(&inputs, 1), Some(7));
        assert_eq!(primed.priced(&inputs[..1], 1), None);
        assert_eq!(primed.priced(&inputs, inputs.len()), None);
        assert_eq!(primed.priced(&inputs[1..], 0), None);
        // A sample of another slice is not taken for this one's.
        let (other, _) = super::PrimedSizes::prefix::<4, { u64::MAX }>(&inputs[1..]);
        let mut primed = Some(other);
        super::prime_remaining_sizes(&inputs, &mut primed);
        assert_eq!(primed.unwrap().start, inputs.as_ptr() as usize);
        // Short command lines are priced too, but not by prime_input_sizes.
        let mut primed = None;
        super::prime_remaining_sizes(&inputs[..8], &mut primed);
        assert_eq!(primed.unwrap().bytes, [NOMINAL; 8]);
        assert!(super::prime_input_sizes(&inputs[..8]).is_none());
    }

    #[test]
    fn recording_rebinds_a_sample_from_a_different_input_slice() {
        let inputs = [missing_input("first"), missing_input("second")];
        let (mut old, _) = super::PrimedSizes::prefix::<1, { u64::MAX }>(&inputs[1..]);
        old.bytes[0] = 7;
        let mut sizes = Some(old);
        let estimate = super::input_bytes_estimate_recording(&inputs, false, &mut sizes);
        let nominal = ESTIMATE_POLICY.nominal_library_bytes();
        assert_eq!(estimate.bytes, Some(2 * nominal));
        assert_eq!(sizes.unwrap().priced(&inputs, 0), Some(nominal));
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
