use bald_args_common::IcfArg;
use bald_elf_replace_admit::warnings::Replay;
use bald_elf_replace_admit::{GcMode, Inspection};
use bald_elf_replace_capacity as capacity;
use bald_elf_replace_churn::commit_changes_with_state as commit;
use bald_elf_replace_complete as complete;
use bald_elf_replace_demand_order::initializers;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_population::DefaultHooks;
use std::io::Write as _;
mod calls {
    use bald_elf_replace_state::calls::{Session, Update};
    /// Preserve the original admission/error order, including state-only edits.
    #[inline(always)]
    pub(super) fn initial<'a>(
        enabled: bool,
        has_inputs: bool,
        empty: &'a Session,
        load: impl FnOnce() -> &'a Result<Session, String>,
    ) -> Result<&'a Session, String> {
        if enabled && has_inputs { load().as_ref().map_err(Clone::clone) } else { Ok(empty) }
    }

    /// Archive replay can admit owners after an initially empty change set.
    #[inline(always)]
    pub(super) fn replayed<'a>(
        enabled: bool,
        named: usize,
        initial: &'a Session,
        load: impl FnOnce() -> &'a Result<Session, String>,
    ) -> Result<&'a Session, String> {
        if enabled && named == 0 { load().as_ref().map_err(Clone::clone) } else { Ok(initial) }
    }

    #[inline(always)]
    pub(super) fn finish(loaded: Option<Result<Session, String>>, empty: Session) -> Result<Option<Update>, String> {
        Ok(loaded.transpose()?.unwrap_or(empty).finish())
    }
}
use bald_args_elf::{LinkArgs, OutputKind};
use bald_elf_replace::{Changed, Options};
use bald_elf_replace_elf::TlsCalls;
use bald_elf_replace_exports as exports;
use bald_elf_replace_names::Renames;
use bald_elf_replace_object::Object;
use bald_elf_replace_old::changed_objects;
use bald_elf_replace_refused::Refused;
use bald_elf_replace_state::{State, beside as state_path, calls::Proof};
use bald_fast_relink_plan::{FastRelinkMiss, FastVerdict, ForeignChanges, ForeignVerdict};
use bald_input_cache_state::{CacheCommit, CacheRead};
use bald_input_load::InputContext;
struct CodeTransformations {
    forward_branches: bool,
    cortex_errata: bool,
    rewrite_landing_pads: bool,
}

impl CodeTransformations {
    fn any(&self) -> bool {
        self.forward_branches || self.cortex_errata || self.rewrite_landing_pads
    }

    fn restores_pads(&self, machine: u16, lld: bool) -> bool {
        self.rewrite_landing_pads
            && (machine == bald_elf_types::EM_X86_64 || lld && machine == bald_elf_types::EM_AARCH64)
    }
}

/// Only final images pass admission. A PIE and a shared library can both
/// have ET_DYN headers, so keep the linker's decision for both passes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FinalImage {
    Executable,
    Shared,
}
impl FinalImage {
    fn of(kind: OutputKind) -> Self {
        if kind.is_shared() { Self::Shared } else { Self::Executable }
    }

    fn tls_calls(self) -> TlsCalls {
        match self {
            Self::Executable => TlsCalls::Relax,
            Self::Shared => TlsCalls::Keep,
        }
    }
}

/// Refuse if the patch asked the cache for a record that is damaged on disk. Such a record reads as an empty one,
/// which can look like an object that uses no name. So this has to follow every read of the cache and precede every
/// write to the output or the cache.
fn intact(loaded: &bald_input_cache_format::Loaded<'_>) -> Result<(), String> {
    if loaded.reads_intact() { Ok(()) } else { Err("the relink cache is damaged".into()) }
}

pub struct Attempt<'a> {
    began: std::time::Instant,
    changes: ForeignChanges,
    elf: &'a bald_args_elf::ElfArgs,
    state: Option<bald_elf_replace_state::Fetching>,
    gc: GcMode,
    default_hooks: DefaultHooks,
    relax: bool,
    lld: bool,
    dead_reloc: Vec<(String, u64)>,
    miss: FastRelinkMiss,
    stats: bool,
    parallel: bool,
    shuffled: bool,
    localizes: bool,
    /// `--discard-all`: `.symtab` lists no input's locals.
    discard_locals: bool,
    gnu_unique: bool,
    named_order: bool,
    output: FinalImage,
    loaded_words: bald_elf_replace::LoadedWords,
    icf: IcfArg,
    /// The link rewrites code by what its bytes are: branches to branches; errata or landing pads.
    code: CodeTransformations,
    property_options: bald_elf_replace_properties::Options,
    provided: rustc_hash::FxHashSet<Vec<u8>>,
    required: rustc_hash::FxHashSet<Vec<u8>>,
    /// The names `--defsym` defines.
    assigned: Vec<Vec<u8>>,
    /// The names `--defsym` gives another name to.
    aliased: rustc_hash::FxHashSet<Vec<u8>>,
    /// The options let an executable's strong references stay undefined.
    ignores_undefined: bool,
    inputs: &'a [bald_args_common::Input<'a>],
    exports: Option<std::sync::Arc<exports::Policy>>,
    /// The archives of `--exclude-libs`.
    excluded: &'a [String],
    /// The link's version script, which makes the names it does not keep
    /// global local.
    script: Option<std::sync::Arc<bald_version_script::VersionScript>>,
}
/// Whether a re-placing patch changed the output since its full link: the
/// in-place patch's records then describe another image.
pub fn active(cache: CacheRead<'_>) -> bool {
    cache.loaded().zip(cache.cache_path()).is_some_and(|(loaded, path)| {
        loaded.elf_state.is_some() || State::blocks_in_place(&state_path(path), &loaded.generation, loaded.out_size)
    })
}
/// The relink's changed inputs, if the in-place patch declined in a way the
/// re-placing patch may handle; else why not, when it is worth saying.
pub fn prepare<'cmd>(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    args: &LinkArgs<'cmd, '_>,
    verdict: &FastVerdict,
    retry: Option<bald_fast_relink_cache::retry::ReplaceRetry<'_, '_>>,
) -> Result<Attempt<'cmd>, Option<String>> {
    let elf = args.elf;
    if !elf.linking.incremental {
        if matches!(verdict, FastVerdict::Full(_)) {
            bald_elf_replace_spaced::rested(context.cache_read().cache_path());
        }
        return Err(None);
    }
    // Read before this link's record replaces it.
    let previous = bald_elf_replace_churn::exchange(context.cache_read());
    let spaced = || bald_elf_replace_spaced::Record::of(context.cache_read().cache_path());
    let FastVerdict::Full(miss) = verdict else {
        if matches!(verdict, FastVerdict::Patch(_)) && bald_elf_replace_admit::refusal(args).is_some() {
            spaced().served();
        }
        return Err(None);
    };
    let began = bald_elf_replace_spaced::begin();
    // A unit swapped for another leaves the list as long: no rename then.
    let inspection =
        Inspection::for_miss(miss).ok_or_else(|| Some(format!("the relink needs a full link ({miss:?})")))?;
    if let Some(why) = bald_elf_replace_admit::refusal(args) {
        spaced().unserved();
        return Err(Some(why.into()));
    }
    // The options above are the command line's: an implicit script's
    // were applied only after expansion, in the full link.
    if bald_fast_relink_probe::scripted(context.cache_read().cache_path()) {
        spaced().unserved();
        return Err(Some("a link with an implicit linker script is not re-placed".into()));
    }
    let budget_retry = paused(context.cache_read(), &mut spaced(), inspection)?;
    let output = FinalImage::of(elf.output_kind);
    let script = elf.dynamic.version_script.clone().map(std::sync::Arc::new);
    let exports = exports::Policy::of(elf, script.clone()).map(std::sync::Arc::new);
    let required = bald_elf_replace_admit::required(args);
    if inspection == Inspection::Broad {
        capacity::image_supported(context.cache_read(), output.tls_calls()).map_err(Some)?;
    }
    let state = fetched(context.cache_read(), args.common.threads != Some(1));
    let changes = if inspection == Inspection::Churn {
        churned(par, context, args, previous)?
    } else {
        inspected(par, context, args, retry, (began, budget_retry))?
    };
    // The verdict has no renames to check: the refused proof took them with it.
    let changes = named(changes, context.cache_read().chroot())?;
    Ok(attempt(args, *miss, changes, Setup { began, state, output, script, exports, required }))
}

/// Refuse while the attempts of this output rest, and say whether this one tries again what was over budget.
fn paused(
    cache: CacheRead<'_>,
    previous_pause: &mut bald_elf_replace_spaced::Record,
    inspection: Inspection,
) -> Result<bool, Option<String>> {
    let budget_retry = inspection != Inspection::Churn && previous_pause.checks_budget() && !active(cache);
    if let Some(backoff) = previous_pause.skips()
        && !budget_retry
    {
        bald_elf_replace_spaced::wait(backoff);
        // Only objects a re-placing patch laid out take a quiet edit. A
        // rebuild that changed nothing is still told so: Cargo rewrites a
        // library whose code is unchanged (a test-only edit, a touched
        // file), which an in-place patch cannot read for its budget, and
        // linking it in full took Bald's own debug build 1.1 s against
        // 0.15 s. The first input found changed ends the attempt
        // (`bald_elf_replace_spaced::looks_for_unchanged`).
        if !active(cache) {
            if inspection == Inspection::Churn {
                return Err(bald_elf_replace_spaced::waiting().err());
            }
            bald_elf_replace_spaced::wait_for_unchanged();
        }
    }
    Ok(budget_retry)
}

fn fetched(cache: CacheRead<'_>, parallel: bool) -> Option<bald_elf_replace_state::Fetching> {
    let (loaded, path) = cache.loaded().zip(cache.cache_path())?;
    let identity = (loaded.generation, loaded.out_size, loaded.elf_state);
    Some(State::fetch_for_image(state_path(path), identity, parallel))
}

/// `changes`, unless the output can depend on the name of an input that they rename.
fn named(changes: ForeignChanges, root: Option<&std::path::Path>) -> Result<ForeignChanges, Option<String>> {
    if bald_fast_relink_probe::changes_are_name_free(&changes, root) {
        Ok(changes)
    } else {
        Err(Some("the name of a renamed input can reach the output".to_owned()))
    }
}

/// What changed besides codegen units that came or went.
fn churned(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    args: &LinkArgs<'_, '_>,
    previous: Option<bald_elf_replace_churn::Record>,
) -> Result<ForeignChanges, Option<String>> {
    // A dependency file would list the cached link's inputs.
    if args.common.dependency_file.is_some() {
        return Err(Some("a dependency file needs a full link".into()));
    }
    bald_elf_replace_churn::churned(par, context.cache_read(), previous, &args.common.inputs)
        .map_err(|reason| Some(format!("the relink needs a full link: {reason}")))
}

/// What changed in a link with the same inputs, by name or by place.
fn inspected(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    args: &LinkArgs<'_, '_>,
    retry: Option<bald_fast_relink_cache::retry::ReplaceRetry<'_, '_>>,
    (began, budget_retry): (std::time::Instant, bool),
) -> Result<ForeignChanges, Option<String>> {
    let inspect = || bald_fast_relink_probe::cached_replace_relink(par, context.cache_read(), &args.common.inputs);
    match retry.and_then(|retry| retry.inspect(par, context.cache_read())).unwrap_or_else(inspect) {
        ForeignVerdict::Changed(changes) => Ok(changes),
        ForeignVerdict::Full(_) if bald_elf_replace_spaced::looks_for_unchanged() => {
            Err(bald_elf_replace_spaced::waiting().err())
        }
        ForeignVerdict::Full(miss) => {
            let budget = matches!(
                miss,
                FastRelinkMiss::InspectionBytePolicy { .. } | FastRelinkMiss::InspectionFilePolicy { .. }
            );
            bald_elf_replace_spaced::Record::of(context.cache_read().cache_path()).inspected(
                began.elapsed(),
                budget,
                budget_retry,
            );
            Err(Some(format!("its changed inputs: {miss:?}")))
        }
        ForeignVerdict::Null(plan) if active(context.cache_read()) && !Renames::of(plan.rename.as_ref()).is_empty() => {
            Ok(ForeignChanges::new(plan.into_update(), Vec::new()))
        }
        ForeignVerdict::Null(_) => Err(None),
    }
}

/// What an attempt has besides its options and changes.
struct Setup {
    began: std::time::Instant,
    state: Option<bald_elf_replace_state::Fetching>,
    output: FinalImage,
    script: Option<std::sync::Arc<bald_version_script::VersionScript>>,
    exports: Option<std::sync::Arc<exports::Policy>>,
    required: rustc_hash::FxHashSet<Vec<u8>>,
}

fn attempt<'cmd>(
    args: &LinkArgs<'cmd, '_>,
    miss: FastRelinkMiss,
    changes: ForeignChanges,
    setup: Setup,
) -> Attempt<'cmd> {
    let elf = args.elf;
    let Setup { began, state, output, script, exports, required } = setup;
    Attempt {
        began,
        elf,
        changes,
        state,
        gc: GcMode::of(args),
        default_hooks: DefaultHooks { init: args.common.init.is_none(), fini: elf.linking.fini.is_none() },
        relax: elf.optimization.relax,
        lld: elf.linking.ld_lld,
        dead_reloc: elf.linking.z_flags.dead_reloc.clone(),
        miss,
        stats: args.common.stats,
        discard_locals: args.common.discard_locals,
        gnu_unique: elf.linking.gnu_unique,
        parallel: args.common.threads != Some(1),
        localizes: elf.output_kind == OutputKind::Pie
            || elf.linking.ld_lld
            || output == FinalImage::Shared
            || elf.linking.export_dynamic
            || elf.dynamic.dynamic_list.is_some()
            || elf.dynamic.version_script.is_some(),
        output,
        loaded_words: bald_elf_replace::LoadedWords {
            packs_relative: elf.layout.pack_relative_relocs,
            applied: elf.layout.content.apply_dynamic_relocs,
        },
        icf: args.common.icf,
        code: CodeTransformations {
            forward_branches: elf.optimization.branch_to_branch,
            cortex_errata: elf.optimization.fix_cortex_a53_843419 || elf.optimization.fix_cortex_a53_835769,
            rewrite_landing_pads: elf.linking.z_flags.cet.rewrite_endbr,
        },
        property_options: bald_elf_replace_properties::Options::of(elf),
        named_order: elf.layout.section_order == bald_args_elf::SectionOrder::SortByName,
        shuffled: matches!(
            elf.layout.section_order,
            bald_args_elf::SectionOrder::Shuffle(_) | bald_args_elf::SectionOrder::ShuffleMatching(_)
        ),
        required,
        assigned: (elf.dynamic.defsyms.iter().map(|(name, _)| name))
            .chain(elf.dynamic.defsym_aliases.iter().map(|(name, _)| name))
            .map(|name| name.as_bytes().to_vec())
            .collect(),
        aliased: elf.dynamic.defsym_aliases.iter().map(|(_, name)| name.as_bytes().to_vec()).collect(),
        ignores_undefined: output != FinalImage::Shared
            && (!elf.linking.unresolved.checks_object_undefined(elf.output_kind, false)
                || !elf.linking.ignore_unresolved.is_empty()),
        inputs: &args.common.inputs,
        exports,
        excluded: &elf.dynamic.exclude_libs,
        script,
        provided: elf
            .dynamic
            .extraction_definitions
            .iter()
            .filter(|(_, _, provide, _)| *provide)
            .map(|(name, _, _, _)| name.clone())
            .collect(),
    }
}

/// Consume one attempt. A success includes replaying its retained diagnostics.
/// On refusal the full link issues its own diagnostics instead.
#[expect(clippy::too_many_arguments, reason = "The diagnostic sink accompanies the output transaction")]
pub fn run(
    par: &bald_par::Par,
    attempt: Attempt<'_>,
    context: &InputContext<'_>,
    cache: CacheCommit<'_>,
    output: &std::path::Path,
    transaction: &bald_output_io::OutputTransaction,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    timer: &mut bald_timing::Timer,
) -> Result<(), String> {
    let small = attempt.state.as_ref().is_some_and(bald_elf_replace_state::Fetching::small);
    let state = attempt.state.as_ref().map_or(Ok(None), bald_elf_replace_state::Fetching::take);
    let quiet = state
        .as_ref()
        .ok()
        .and_then(Option::as_ref)
        .filter(|_| small && attempt.icf == IcfArg::None && !attempt.code.any())
        .and_then(|s| bald_elf_replace_again::schedule::QuietInput::single(&attempt.changes, s));
    let serial = quiet.is_some();
    let run = |par: &bald_par::Par| place(par, &attempt, context, cache, output, transaction, (state, quiet), timer);
    let placed = if serial { run(par) } else { bald_elf_replace_again::schedule::sized(par, output, run) };
    // Read now: the attempt may have noted something beside it.
    let spaced = bald_elf_replace_spaced::Record::of(context.cache_read().cache_path());
    match &placed {
        Ok(()) => {
            spaced.placed(attempt.began.elapsed());
            for warning in &attempt.changes.cache.warnings {
                diagnostics.replay_warning(warning);
            }
        }
        Err(reason) => spaced.refused_for(attempt.began.elapsed(), reason),
    };
    placed
}

#[expect(clippy::too_many_arguments, reason = "the link's `Par` joins the inputs it already took")]
fn place(
    par: &bald_par::Par,
    attempt: &Attempt<'_>,
    context: &InputContext<'_>,
    cache: CacheCommit<'_>,
    output: &std::path::Path,
    transaction: &bald_output_io::OutputTransaction,
    prepared: (Result<Option<State>, String>, Option<bald_elf_replace_again::schedule::QuietInput>),
    timer: &mut bald_timing::Timer,
) -> Result<(), String> {
    timer.phase("replace-prove");
    const RECHECK: &str = "the edit needs fresh input diagnostics";
    let read = cache.read();
    let loaded = read.loaded().ok_or("the cache is unreadable")?;
    let size = std::fs::metadata(output).map_or(0, |meta| meta.len() as usize);
    let loose = bald_elf_replace_budget::loose(&attempt.changes);
    // Unlike an object's, no change of a library's interface is re-placed: that is why, not its size.
    if loose.clone().any(bald_elf_replace_budget::library) {
        return Err("a shared library now exports or needs other symbols".into());
    }
    bald_elf_replace_budget::sooner(loose.clone(), size, || bald_elf_replace_budget::rustc(loaded))?;
    bald_elf_replace_budget::fewer(loose.count(), size, loaded)?;
    let renames = Renames::of(attempt.changes.cache.rename.as_ref());
    let null_only = matches!(Replay::for_edit(loaded, &attempt.changes, attempt.elf), Replay::UnchangedInputs);
    if null_only && (attempt.changes.churn.is_some() || attempt.changes.cache.rename.is_some()) {
        return Err(RECHECK.into());
    }
    let cache_path = read.cache_path().ok_or("no relink cache")?;
    let (state, precomputed) = prepared;
    let state = state?;
    let remembered = if state.is_none() { bald_elf_replace_verified::load(cache_path, loaded) } else { Vec::new() };
    if attempt.stats && !remembered.is_empty() {
        let _ = writeln!(std::io::stderr(), "bald: archive member proofs: {} retained hashes", remembered.len());
    }
    let noted = if state.is_none() { bald_elf_replace_verified::noted(par, cache_path, loaded) } else { Vec::new() };
    if attempt.stats && !noted.is_empty() {
        let _ = writeln!(std::io::stderr(), "bald: archive member hashes: {} noted by the link", noted.len());
    }
    let remembered: Vec<(String, u64)> = remembered.into_iter().chain(noted).collect();
    let file =
        std::fs::OpenOptions::new().read(true).write(true).open(output).map_err(|_| "the output cannot be opened")?;
    // Read-only on macOS: see `bald_wasm_replace_relink`. A second open would refuse Linux's lease.
    let view = if cfg!(target_os = "macos") { std::fs::File::open(output) } else { file.try_clone() };
    // SAFETY: the output, whose identity is checked once it is staged; the patch reads it before it writes anything.
    let map = view.and_then(|view| unsafe { memmap2::Mmap::map(&view) }).map_err(|_| "the output cannot be mapped")?;
    let image: &[u8] = &map;
    // Null archive edits never load this proof. Real cache owners share one generation-checked lazy result.
    let hidden_call_proof = bald_par::Once::new();
    let load_hidden_calls = || {
        hidden_call_proof
            .get_or_init(|| bald_elf_replace_state::calls::read(cache_path, &loaded.generation).map(Proof::session))
    };
    let has_hidden_calls = || load_hidden_calls().as_ref().is_ok_and(|calls| !calls.proof().is_empty());
    let shared = attempt.output == FinalImage::Shared;
    // A full link can rewrite individual landing pads even when another input cleared the image-wide feature bit.
    // Restore them on address takes and keep them on forwarding jumps. GNU ignores this option outside x86-64, while
    // LLD also supports AArch64.
    let mut parsed =
        bald_elf_replace_image::Image::parse_with_rewrites(image, attempt.output.tls_calls(), |machine| {
            attempt.code.restores_pads(machine, attempt.lld)
        })?;
    if !null_only && attempt.gc.enabled() && attempt.exports.is_some() && parsed.dynsym.is_none() {
        return Err("a static image exports nothing, so no name keeps an unused section".into());
    }
    let keys = cache.name_hash_keys().ok_or("no cache name keys")?;
    let mut precomputed = precomputed;
    // Only a previous selection on this exact command establishes unique
    // input positions without rebuilding the order map.
    if !null_only
        && let Some(s) = state.as_ref()
        && precomputed.as_ref().is_some_and(|input| input.keeps_selection())
        && attempt.gc == GcMode::Ordinary
        && attempt.exports.is_none()
        && !parsed.pie
        && parsed.dynamic.is_none()
        && capacity::check(par, &parsed, Some(s), &attempt.changes, true).is_ok()
    {
        capacity::supports(&parsed)?;
        let (inputs, _) = changed_objects(par, loaded, &parsed, Some(s), &attempt.changes, (&[], &Default::default()))?;
        if let Some(quiet) = { bald_elf_replace_again::plan(par, &parsed, Some(s), &inputs, false, precomputed.take()) }
        {
            intact(loaded)?;
            drop(parsed);
            drop(map);
            timer.phase("replace-inputs");
            let destination = (&file, output, transaction);
            return quiet.apply(par, state.unwrap_or_default(), destination, (cache, &attempt.changes), false, timer);
        }
    }
    let (room, snapshot) = bald_elf_replace_room::snapshot(cache_path, &loaded.generation);
    bald_elf_replace_zeroed::load_with_empty(snapshot);
    parsed.priorities = bald_elf_replace_zeroed::of(&loaded.generation).map(|noted| {
        let noted = noted.get(&bald_elf_replace_zeroed::PRIORITIES).map_or(&[][..], Vec::as_slice);
        bald_elf_replace_arrays::priorities(state.as_ref().map(|state| &state.arrays), noted)
    });
    let eager = bald_elf_replace_demand_order::positions(attempt.inputs);
    bald_elf_replace_demand::archive::note_order(attempt.inputs, &attempt.assigned);
    let directly = |key: &str| eager.contains_key(&bald_elf_replace_old::stable(key));
    let reach = if attempt.gc.enabled() {
        parsed.kept = bald_elf_replace_kept::Kept::read_with_empty(snapshot).map(std::sync::Arc::new);
        bald_elf_replace_reach::Reach::read(cache_path, &loaded.generation)
    } else {
        None
    };
    capacity::check(par, &parsed, state.as_ref(), &attempt.changes, attempt.gc.enabled())?;
    // What identical code folding put where, which the image does not show.
    parsed.folds = if attempt.icf != IcfArg::None {
        let mut folds = bald_elf_replace_folds::Folds::read(par, cache_path, &loaded.generation)?;
        if let (Some(folds), Some(state)) = (&mut folds, &state) {
            let again = state.objects.iter().filter(|object| object.present.is_none());
            let owner = |key| bald_elf_replace_old::order(par, loaded, key).and_then(|order| u32::try_from(order).ok());
            folds.retain_unchanged(&again.map(|object| owner(&object.key).unwrap_or(u32::MAX)).collect());
        }
        folds.map(std::sync::Arc::new)
    } else {
        None
    };
    // Merging the index drops the `$d` labels of its inputs from `.symtab`
    // after the link noted which entry each symbol has.
    if parsed.elf.header.machine != bald_elf_types::EM_X86_64 && parsed.elf.find(b".debug_names").is_some() {
        return Err("a merged debug index moved the symbol table's entries".into());
    }
    let mut shelf =
        Shelf::new(loaded, &attempt.changes, state.as_ref(), keys, context, parsed.elf.header.machine, &eager);
    shelf.folded = parsed.folds.is_some();
    let tables = std::cell::OnceCell::new();
    let ordinary = attempt.gc == GcMode::Ordinary
        && eager.len() == attempt.inputs.len()
        && attempt.changes.churn.is_none()
        && attempt.exports.is_none();
    let demand = complete::gc::preflight(par, ordinary, &shelf, &tables)?;
    let call_metadata = !attempt.lld && !shared && parsed.pie && parsed.symtab.is_some();
    if call_metadata {
        parsed.has_gnu_hidden_calls = Some(&has_hidden_calls);
    }
    let (inputs, verified) =
        changed_objects(par, loaded, &parsed, state.as_ref(), &attempt.changes, (&remembered, &shelf.recorded))?;
    let empty = Proof::default().session();
    let initial_calls = calls::initial(call_metadata, !inputs.is_empty(), &empty, load_hidden_calls)?;
    let verified: Vec<_> = remembered.into_iter().chain(verified).collect();
    let replay = matches!(demand, complete::gc::Demand::ArchiveEdit);
    // A changed archive may contain no live edits. Preserve that null proof
    // even on an image without the tables a real re-placement requires.
    if replay || !inputs.is_empty() {
        capacity::supports(&parsed)?;
        capacity::text_relocations(&parsed, attempt.lld)?;
    }
    timer.phase("replace-inputs");
    if inputs.is_empty() && !replay {
        demand.unchanged()?;
        intact(loaded)?;
        drop(parsed);
        drop(map);
        if let Some(state) = state {
            commit(par, cache, &attempt.changes, &[], renames.save(state, cache_path, verified)?);
        } else {
            commit(par, cache, &attempt.changes, &[], None);
            let ledger = renames.remember(State::default(), verified)?.unchanged;
            bald_elf_replace_verified::save(par, cache, loaded, &ledger);
        }
        bald_input_cache_state::set_recent_fast_relink_best_effort(cache, true);
        timer.phase("null-link");
        return Ok(());
    }
    if null_only {
        return Err(RECHECK.into());
    }
    // A quiet edit of objects laid out before is written where they are, unless the link reads code.
    let read = attempt.icf != IcfArg::None || attempt.code.any() || attempt.changes.churn.is_some();
    let parallel = attempt.parallel && precomputed.is_none();
    if let Some(quiet) = {
        bald_elf_replace_again::plan(
            par,
            &parsed,
            state.as_ref(),
            &inputs,
            read || !matches!(demand, complete::gc::Demand::Admitted),
            precomputed,
        )
    } {
        intact(loaded)?;
        // (The output is staged only with no mapping of it left.)
        drop((tables, parsed));
        drop(shelf);
        drop(map);
        let (output, changes) = ((&file, output, transaction), (cache, &attempt.changes));
        return quiet.apply(par, renames.follow(state.unwrap_or_default())?, output, changes, parallel, timer);
    }
    bald_elf_replace_spaced::waiting()?;
    bald_elf_replace_old::tried(
        par,
        &inputs,
        (image.len(), loaded, cache_path),
        attempt.code.forward_branches,
        state.as_ref(),
    )?;
    let routes = bald_elf_replace_routes::ValidatedBranchRoutes::for_patch(snapshot, attempt.code.forward_branches)?;
    let mut changed = Vec::with_capacity(inputs.len());
    let mut visibility = bald_elf_replace_imports::Visibility::default();
    for input in inputs {
        let object = Object::parse_in(par, input.data, &shelf.copies)?;
        bald_elf_replace_imports::visibility(par, loaded, &input.key, &object, keys, &mut visibility);
        changed.push(Changed { key: input.key, hash: input.hash, object, old: input.old });
    }
    let provided = shelf.others.script_names(par)?;
    for c in &changed {
        for (i, symbol) in c.object.symbols.iter().enumerate() {
            let name = c.object.symbol_name(i);
            if symbol.binding() != bald_elf_types::STB_LOCAL
                && (attempt.provided.contains(name) || provided.contains(name))
            {
                return Err("an edited script-provided binding needs a full link".into());
            }
        }
    }
    // Under `--icf=safe` a function whose address is taken is folded with nothing. One the link folded that a changed
    // object now takes the address of would be two functions at one address.
    if let Some(folds) = parsed.folds.as_deref().filter(|_| attempt.icf == IcfArg::Safe) {
        let taken = |c: &Changed<'_>| {
            c.old.present.is_none()
                && bald_elf_replace_copies::significant(&c.object).any(|name| folds.named(name).is_some())
        };
        if changed.iter().any(taken) {
            return Err("an edit takes the address of a function the link folded".into());
        }
    }
    let moved = |name: &bald_elf_replace_state::Name| {
        (name.body.0 != name.address.0).then(|| (name.name.clone(), (name.address.0, name.body.0)))
    };
    parsed.pinned =
        state.iter().flat_map(|state| &state.objects).flat_map(|o| o.names.iter().filter_map(moved)).collect();
    if attempt.localizes {
        parsed.set_localized(bald_elf_replace_localized::resolver(&parsed, loaded, state.as_ref(), keys));
    }
    // Each thread's block is as large as the order of its variables makes
    // it, with the padding between them: the loader reads that size.
    if attempt.shuffled && parsed.tls.is_some() {
        return Err("a shuffled link orders thread-local data afresh".into());
    }
    let named = changed.len();
    let mut closure = bald_elf_replace_moves::Closure::default();
    let mut template = None;
    // The imports no section the patch keeps turned out to use: those it would add, and earlier patches'.
    let settled = std::cell::RefCell::new((Vec::new(), Vec::new(), Vec::new(), false));
    let relaid = std::cell::RefCell::new(bald_elf_replace_relay::Relaid::default());
    let roots = ordinary.then_some(&attempt.required);
    let mut gc = complete::gc::Collection::read(par, &parsed, &shelf, &changed, roots, attempt.default_hooks, demand)?;
    if let complete::gc::Collection::Archive(s) = &gc
        && let Some(inputs) = s.property_sources(&shelf)?
    {
        attempt.property_options.verify_selected(par, &mut parsed, inputs, context, attempt.lld)?;
    }
    if replay && changed.is_empty() && matches!(&gc, complete::gc::Collection::Archive(s) if s.unchanged()) {
        intact(loaded)?;
        commit(par, cache, &attempt.changes, &[], None);
        bald_input_cache_state::set_recent_fast_relink_best_effort(cache, true);
        timer.phase("null-link");
        return Ok(());
    }
    let calls = calls::replayed(call_metadata, named, initial_calls, load_hidden_calls)?;
    if attempt.gc.enabled() && !matches!(gc, complete::gc::Collection::Archive(_)) {
        bald_elf_replace_winners::competitors(par, &parsed, &mut changed, &shelf)?;
    }
    let mut checked = complete::sooner::template(changed, &shelf, (par, &parsed, &attempt.required))?;
    let collects = attempt.gc.enabled();
    let live_only = collects && attempt.exports.is_none() && !shared;
    let patched_in = state.as_ref().map_or(&[][..], |s| &s.imports);
    let answered = std::cell::Cell::new(None);
    let in_order = |image: &bald_elf_replace_image::Image<'_>, gc: &_, changed: &[Changed<'_>]| {
        let follows = matches!(gc, complete::gc::Collection::Archive(_));
        let gnu_static = !follows && !attempt.lld && !image.pie && image.dynamic.is_none();
        let (names, asked) = ((keys, &eager), (gnu_static, &answered));
        bald_elf_replace_demand_order::unchanged(par, (loaded, &shelf), image, state.as_ref(), changed, names, asked)
    };
    let (mut patched, bounds_unused, unimported) = 'round: loop {
        let grows = attempt.exports.as_ref().is_some_and(|policy| policy.grows);
        let mut exported = rustc_hash::FxHashSet::default();
        if let Some(policy) = &attempt.exports {
            exported.extend(policy.added(par, &parsed, checked.changes())?);
        }
        let hidden = visibility.prove(
            par,
            &parsed,
            &shelf,
            keys,
            &|name| attempt.exports.as_ref().is_some_and(|p| p.exports(name, true)),
            attempt.lld,
        )?;
        // Asked first, as it refuses the most: an edit seldom has more objects laid out, and then it is answered.
        in_order(&parsed, &gc, checked.changes())?;
        let complete::Completed { changed: all, mut unused, wanted, dead } =
            complete::complete(par, &parsed, checked, &shelf, &tables, grows, &mut gc, live_only)?;
        checked = all;
        if checked.settle(par, &parsed, &shelf, collects)? {
            continue;
        }
        let rebound = match &gc {
            complete::gc::Collection::Archive(s) => Some(s.rebound()),
            complete::gc::Collection::Unknown | complete::gc::Collection::Direct(_) => None,
        };
        checked.apply(par, (&parsed, &attempt.required, attempt.elf), &shelf, &gc, &mut unused, calls.proof())?;
        let changed = checked.changes();
        bald_elf_replace_imports::defined(par, &hidden, changed, &dead)?;
        visibility.kept(
            par,
            &parsed,
            keys,
            changed,
            &shelf,
            &tables,
            attempt.exports.is_some() || !attempt.gc.enabled(),
        )?;
        // The section's name is not among what the cache keeps of it.
        let thread_local = |c: &Changed<'_>| {
            c.old.present.is_none() && c.object.elf.sections.iter().any(|s| s.flags & bald_elf_types::SHF_TLS != 0)
        };
        if attempt.named_order && changed.iter().any(thread_local) {
            return Err("a link that sorts sections by name places a changed object's thread-local data afresh".into());
        }
        bald_elf_replace_writable::preflight(par, changed, attempt.gc.enabled(), parsed.tls_calls)?;
        bald_elf_replace_unloaded::weakened(par, &shelf, changed)?;
        in_order(&parsed, &gc, changed)?;
        let complete::Bindings { bounds_unused, imports, unimported, exported_bounds } = complete::transitions(
            par,
            &parsed,
            changed,
            (&shelf, &tables),
            &wanted,
            (attempt.localizes, &attempt.required),
            &gc,
        )?;
        bald_elf_replace_unprovided::check(par, &parsed, changed, &shelf, (attempt.ignores_undefined, attempt.lld))?;
        unused.extend(relaid.borrow().unused.iter().cloned());
        unused.retain(|name| !attempt.required.contains(name));
        if let Some(policy) = attempt.exports.as_ref().filter(|_| changed.len() > named) {
            exported.extend(policy.added(par, &parsed, &changed[named..])?);
        }
        timer.phase("replace-scan");
        if attempt.stats {
            complete::report(changed, named, &attempt.miss);
        }
        if attempt.lld {
            bald_elf_replace_ctf::unchanged(&parsed.elf, loaded, changed)?;
        }
        exports::check((par, &parsed, &shelf), changed, &attempt.exports, (attempt.lld, attempt.excluded, &directly))?;
        let assigned = (attempt.assigned.as_slice(), attempt.localizes);
        bald_elf_replace_localized::assigned(par, &parsed, changed.iter().map(|c| &c.object), assigned)?;
        let replan = bald_elf_replace_replan::Slot::default();
        let names = 'plan: loop {
            let mut imports = imports.clone();
            imports.retain(|import| !settled.borrow().0.contains(&import.name));
            let mut unimported = unimported.clone();
            unimported.extend(settled.borrow().1.iter().cloned());
            let empty = rustc_hash::FxHashSet::default();
            let (gc, mut exports) = (attempt.gc.enabled(), grows.then_some(&exported));
            // GNU's RISC-V links export, from an image the loader binds, what
            // live code loads through the GOT, and no new name otherwise.
            let loader = parsed.elf.segments.iter().any(|segment| segment.kind == bald_elf_types::PT_INTERP)
                || parsed
                    .dynamic
                    .as_ref()
                    .is_some_and(|dynamic| dynamic.get(bald_elf_types::DT_NEEDED as u64).is_some());
            let riscv = parsed.elf.header.machine == bald_elf_types::EM_RISCV;
            if riscv {
                bald_elf_replace_loads::attributes(par, &parsed, changed, (&shelf, &tables), attempt.lld)?;
            }
            // Exports follow GOT loads only where a full link's do (no longer
            // RISC-V's: GNU ld PR 31398), so a patch exports what it would.
            let arch = bald_elf_types::Arch::from_machine(parsed.elf.header.machine);
            let loads = riscv
                && !shared
                && arch.is_some_and(|arch| bald_layout_gnu_got_exports::enabled(arch, attempt.lld, loader));
            if loads && attempt.exports.is_none() {
                exports = Some(&empty);
            }
            let memo = bald_elf_replace_loads::Memo::default();
            let stands = |name: &[u8]| {
                let policy = |policy: &std::sync::Arc<exports::Policy>| {
                    policy.exports(name, true) || policy.exports(name, false)
                };
                if attempt.exports.as_ref().is_some_and(policy) {
                    return Ok(true);
                }
                bald_elf_replace_loads::stands(
                    par,
                    loaded,
                    &parsed,
                    state.as_ref(),
                    changed,
                    (&shelf, &tables),
                    (name, &memo),
                )
            };
            let (hidden, localized) =
                exports::Policy::hidden(attempt.exports.as_deref(), attempt.lld, parsed.dynsym.is_some(), changed);
            let scripted = exports::scripted((&attempt.script, attempt.lld, &parsed), changed);
            // A link that collects unused sections imports a name only for a
            // section it keeps, which the patch knows once it is planned.
            let kept = |objects: &[(&Object<'_>, &bald_elf_replace_plan::Old)], plan: &bald_elf_replace_plan::Plan| {
                let roots = (exports.unwrap_or(&empty), &attempt.required);
                let unnamed = bald_elf_replace_imports_kept::unnamed(par, &parsed, changed, &shelf, roots);
                let kept = bald_elf_replace_resolve_kept::names(par, objects, plan, &unnamed);
                let added: Vec<_> = imports.iter().map(|import| import.name.clone()).collect();
                let names = (added.as_slice(), patched_in, unimported.as_slice());
                let found = bald_elf_replace_imports_kept::settle(
                    par,
                    &parsed,
                    changed,
                    &shelf,
                    (&kept, reach.as_ref()),
                    (&attempt.required, attempt.elf.linking.gc_keep_exported),
                    names,
                )?;
                let mut settled = settled.borrow_mut();
                (settled.2, settled.3) = (found.used, found.more);
                relaid.borrow_mut().note(found.relay);
                if found.dead.is_empty() && found.lost.is_empty() && !relaid.borrow().pending() {
                    return Ok(());
                }
                settled.0.extend(found.dead);
                settled.1.extend(found.lost);
                Err(Refused::Retry)
            };
            let options = Options {
                rebound,
                name_keys: shelf.keys,
                hidden_call_targets: calls,
                hidden,
                localized: localized.into_iter().collect(),
                scripted,
                gc,
                relax: attempt.relax,
                lld: attempt.lld,
                discard_locals: attempt.discard_locals,
                gnu_unique: attempt.gnu_unique,
                dead_reloc: &attempt.dead_reloc,
                unused: &unused,
                exports,
                imports: &imports,
                unimported: &unimported,
                size_relocations: loaded.size_relocations,
                movable: closure.names(),
                pointed: &|plan| {
                    let held = (closure.names(), &attempt.aliased);
                    bald_elf_replace_pointers::pointers(par, &parsed, &shelf, changed, plan, held)
                },
                promotions: closure.promotions(),
                order: shelf.order,
                recorded_order: &|par, key| bald_elf_replace_old::order(par, loaded, key),
                room,
                several: !attempt.shuffled && !attempt.named_order,
                contributions: &|array| bald_elf_replace_old::arrays::contributions(par, loaded, array),
                initializer_place: &|key| initializers::place(par, (loaded, &shelf), changed, &eager, key),
                template: template.as_ref(),
                shared,
                export_stands: if loads { Some(&stands) } else { None },
                kept: if gc { Some(&kept) } else { None },
                routes: &routes,
                exported_bounds: &exported_bounds,
                loaded_words: attempt.loaded_words,
            };
            // Data that must move is read by objects the relink did not change:
            // with those laid out again too, the patch is made.
            let patched =
                bald_elf_replace::patch(par, &parsed, state.clone(), changed, &options, loaded.generation, &replan);
            break 'plan match patched {
                Ok(patched) => break 'round (patched, bounds_unused, unimported),
                Err(Refused::GnuProperties) if !parsed.properties_verified() => {
                    bald_elf_replace_properties::verify(
                        par,
                        &mut parsed,
                        changed,
                        &shelf,
                        &attempt.property_options,
                        attempt.lld,
                    )?;
                    continue 'round;
                }
                Err(Refused::Reason(reason)) => return Err(reason),
                Err(Refused::GnuProperties) => return Err(bald_elf_replace_notes::GNU_PROPERTIES.into()),
                // An unchanged object keeps what a full link drops: laid out again, it keeps only what it uses.
                Err(Refused::Retry) if relaid.borrow().pending() => {
                    checked.adopt(par, &parsed, &shelf, &mut relaid.borrow_mut())?;
                    continue 'round;
                }
                // Only the imports a kept section uses change: the same objects are planned again.
                Err(Refused::Retry) => continue 'plan,
                Err(Refused::Moves(request)) => request,
                // The template is laid out afresh, with every object that has or reads thread-local data; in the
                // link's order, which one that sorts or shuffles its sections does not keep. (A shared library's too:
                // the slots that tell the loader where its own variables are get filled anew,
                // `bald_elf_replace_tls::Refills`.)
                Err(Refused::Template) if template.is_some() || attempt.named_order || attempt.shuffled => {
                    return Err("a changed object's thread-local data changes each thread's block".into());
                }
                Err(Refused::Template) => {
                    template = Some(checked.template_objects(par, &parsed, &shelf, &tables)?);
                    continue 'round;
                }
            };
        };
        let ordinary = !shared
            && !attempt.gc.enabled()
            && attempt.icf == IcfArg::None
            && attempt.script.is_none()
            && attempt.changes.churn.is_none();
        closure = checked.include(par, closure, names, (ordinary, &attempt.required), &parsed, (&shelf, &tables))?;
    };
    let changed = checked.changes();
    shelf.others.none_wanted(par, &patched.unexported)?;
    if !attempt.lld && parsed.dynsym.is_some() {
        let names = (&attempt.script, attempt.excluded, &directly as _);
        shelf.others.none_withheld(par, exports::withheld((&parsed, &patched.state), changed, names))?;
    }
    let placed = patched.state.objects.iter().filter(|object| changed.iter().any(|c| c.key == object.key));
    let placed = placed.flat_map(|object| &object.names).map(|name| (name.name.as_slice(), name.visibility)).collect();
    bald_elf_replace_imports::constrained(par, &parsed, keys, changed, &shelf, placed)?;
    bald_elf_replace_needed::unchanged(par, &parsed, &shelf, changed, (&unimported, patched_in))?;
    if !attempt.lld && !shared {
        bald_elf_replace_weak::rebound::check(par, &parsed, &shelf, changed)?;
    }
    if !attempt.lld {
        let ctf_inputs: Vec<_> = changed.iter().map(|input| (input.key.as_str(), input.object.elf.data)).collect();
        bald_elf_ctf::relink::replace(par, context, &parsed.elf, &ctf_inputs, &mut patched)
            .map_err(|error| error.to_string())?;
    }
    bald_elf_replace_pointers_debug::follow(par, &parsed.elf, parsed.machine, &shelf, &mut patched);
    gc.record(&mut patched.state, changed.len())?;
    timer.phase("replace-plan");
    drop(checked);
    drop(parsed);
    let update = calls::finish(hidden_call_proof.into_inner(), empty)?;
    let old_id =
        patched.build_id.and_then(|(at, len)| Some((image.len(), image.get(at as usize..at as usize + len)?.to_vec())));
    intact(loaded)?;
    let copies = patched.writes.prepare_copies(image, patched.length).map_err(|error| error.to_string())?;
    drop(map);
    if update.is_some() {
        bald_elf_replace_state::calls::invalidate(cache_path)?;
    }
    #[cfg(target_os = "linux")]
    bald_output_spare::release(output, cache_path);
    let provisional = bald_elf_replace_again::ProvisionalImage::stage(output, &file, transaction)?;
    if !bald_input_cache_state::holds_loaded_output(cache.read(), &file) {
        return Err("the output changed since the relink proof".into());
    }
    let mut dirty = Vec::with_capacity(patched.writes.bytes.len());
    let mut state = std::mem::take(&mut patched.state);
    state.bounds_unused = bounds_unused;
    // What each placed object's sections refer to, for the next patch.
    let (_, _, uses, more) = settled.into_inner();
    let laid = |key: &str| uses.iter().any(|(laid, ..)| laid == key);
    bald_elf_replace_imports_kept::outdate(&mut state.objects, more, laid);
    bald_elf_replace_imports_kept::record_uses(&mut state.objects, uses);
    let state = renames.remember(state, verified)?;
    let write = || -> std::io::Result<()> {
        file.set_len(patched.length)?;
        // SAFETY: the staged output this process alone writes.
        let mut map = unsafe { memmap2::MmapMut::map_mut(&file) }?;
        copies.store_in(&mut map, &mut dirty)?;
        patched.writes.store_in(par, &mut map)?;
        dirty.extend(patched.writes.bytes.iter().map(|(at, bytes)| *at as usize..*at as usize + bytes.len()));
        if let Some((at, len)) = patched.build_id.filter(|_| loaded.bid_kind != 2) {
            let field = at as usize..at as usize + len;
            map[field.clone()].fill(0);
            let digest = match old_id.as_ref().filter(|_| bald_build_id_ledger::covers(len)) {
                Some((size, id)) => {
                    bald_build_id_ledger::patched(par, cache_path, &map, (*size, id), field.clone(), &dirty)
                }
                None => bald_output_patch::build_id_bytes(par, &map, len),
            };
            map[field.clone()].copy_from_slice(&digest);
            dirty.push(field);
        }
        Ok(())
    };
    let saved = provisional.write_and_publish(par, &state, cache_path, attempt.parallel, cache, write)?;
    timer.phase("replace-write");
    commit(par, cache, &attempt.changes, &dirty, saved.and_then(|record| record.revision));
    capacity::report(attempt.stats, &state);
    if saved.is_some()
        && let Some(update) = update
    {
        update.commit().save(cache_path, loaded.generation);
    }
    bald_input_cache_state::set_recent_fast_relink_best_effort(cache, true);
    timer.phase("replace-link");
    Ok(())
}
