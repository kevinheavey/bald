use bald_args_diagnostics::Diagnostics;
use bald_args_types::Args;
use bald_error_core::ErrorKind;
use bald_native_types::CliFailure;
use bald_output_io::OutputTransaction;
use bald_subprocess as subprocess;
use std::io::Write as _;

/// Write side reports and the dependency file, publish every output, then
/// release the waiting parent. Any error leaves the generation abandoned.
#[expect(clippy::too_many_arguments, reason = "completion consumes independent reporting and transaction capabilities")]
pub fn complete_link(
    par: &bald_par::Par,
    cache_commit: bald_input_cache_state::CacheCommit<'_>,
    diagnostics: &Diagnostics,
    output_transaction: &OutputTransaction,
    args: &Args<'_>,
    named_output: &std::path::Path,
    command: bald_driver_reports::CommandLine<'_>,
    dependencies: &[std::path::PathBuf],
    phases: &[bald_timing::PhaseSample],
    done: Option<subprocess::Completion>,
    redirect: Option<bald_special_output::Redirect>,
    elf: bool,
) -> bald_error_core::Result<Option<bald_output_retain::Published>> {
    use bald_error::ResultExt as _;

    bald_input_cache_state::validate_recording(cache_commit).with_kind(ErrorKind::InternalInvariant)?;
    bald_driver_reports::write_side_reports(
        par,
        diagnostics,
        output_transaction,
        args,
        command,
        dependencies,
        phases,
        elf,
    )
    .with_kind(ErrorKind::Environment)?;
    let blocked = bald_args_diagnostics::warnings_block_output(
        args.common.fatal_warnings,
        diagnostics.fatal_warnings(),
        elf && !args.elf.linking.ld_lld && args.elf.linking.noinhibit_exec && diagnostics.forces_output(),
    );
    // Written before the caller is released so the build sees it on completion.
    if let Some(path) = &args.common.dependency_file {
        bald_driver_reports::write_dependency_file_for_link(
            par,
            path,
            named_output,
            dependencies,
            &args.common.aux_files,
            output_transaction,
            elf && blocked,
        )
        .with_kind(ErrorKind::Environment)?;
    }
    if blocked {
        return Err(bald_error::fatal_warnings());
    }
    if let Some(output) = cache_commit.output_path()
        && !bald_input_cache_state::fast_relink_committed(cache_commit.read())
    {
        bald_input_cache_store::settle_written(cache_commit, output_transaction.resolve(output));
    }
    // Rename the finished outputs into place before anything reads them by
    // name, and before the build system is told the link is done.
    output_transaction.publish(par).with_kind(ErrorKind::Environment)?;
    let redirected = redirect.is_some();
    let cleanup =
        redirect.map(|output| output.finish(!args.common.relocatable)).transpose().with_kind(ErrorKind::Environment)?;
    if args.pe.force_exe_suffix && !args.common.relocatable && !args.elf.linking.ld_lld && !redirected {
        copy_with_exe_suffix(named_output).with_kind(ErrorKind::Environment)?;
    }
    bald_input_cache_store::settle_output_before_release(par, cache_commit, done.is_some());
    #[cfg(target_os = "linux")]
    let apart = bald_output_retain::apart::released(cache_commit.read()).map(bald_output_retain::Published::Apart);
    #[cfg(not(target_os = "linux"))]
    let apart = None;
    let snapshot = if apart.is_some() {
        apart
    } else if elf
        && bald_output_retain::driven_by_rustc(args.common.inputs.iter().filter_map(|input| {
            match (&input.kind, input.direct) {
                (bald_args_common::InputKind::File(std::borrow::Cow::Borrowed(path)), true) => Some(*path),
                _ => None,
            }
        }))
    {
        bald_output_retain::published(cache_commit, done.is_some())
    } else {
        None
    };
    if args.common.stats
        && let Some(snapshot) = &snapshot
    {
        let _ = writeln!(std::io::stderr(), "bald: output retention: {}", snapshot.method());
    }
    // What a link in full took, for the patch that would stand in for it
    // next time to be measured against.
    // (Only a link that looked for a patch began to be measured.)
    if args.elf.linking.incremental {
        bald_elf_replace_spaced::linked(cache_commit.cache_path());
    }
    if let Some(rollback) = cache_commit.read().rollback() {
        rollback.keep_restored();
    }
    if let Some(completion) = done {
        // Before the parent exits: a next link may start at once, and should
        // not read this process's teardown threads as other work.
        bald_exiting::register();
        subprocess::notify_parent(completion)
            .map_err(|error| anyhow::Error::new(error).context("cannot signal completed link"))
            .with_kind(ErrorKind::Environment)?;
    }
    drop(cleanup);
    Ok(snapshot)
}

/// What copies the output for the next link: run once the cache has settled
/// it. `None` for an output that no link found deleted.
pub fn retention<'arg>(
    cache: bald_input_cache_state::CacheCommit<'_>,
    output: &std::path::Path,
    direct: impl Iterator<Item = &'arg str>,
    published: Option<bald_output_retain::Published>,
    forked: bool,
) -> Option<Retention> {
    let path = cache.cache_path()?;
    #[cfg(target_os = "linux")]
    let apart = matches!(published, Some(bald_output_retain::Published::Apart(_)));
    #[cfg(not(target_os = "linux"))]
    let apart = false;
    if !apart && !(bald_output_retain::driven_by_rustc(direct) && bald_output_deleted::keeps_copy(path)) {
        return None;
    }
    let (output, path) = (output.to_path_buf(), path.to_owned());
    if !forked && !apart {
        return Some(Retention::Deferred(Box::new(move |par, context| {
            bald_output_retain::digest::retain_recorded(par, context, &output, &path);
            bald_output_superseded::sweep(&output, &path);
        })));
    }
    let seal = bald_input_cache_state::published_seal(cache.read(), &output);
    let unwritten = bald_input_cache_state::output_digests(cache.read())
        .map_or_else(Vec::new, |digests| digests.unwritten().to_vec());
    Some(Retention::Beside(Box::new(move |par: &bald_par::Par| {
        bald_output_retain::retain_sealed(par, &output, &path, seal, &unwritten, published);
        if !apart {
            bald_output_superseded::sweep(&output, &path);
        }
    })))
}

type Deferred = dyn FnOnce(&bald_par::Par, &bald_input_load::InputContext<'_>) + Send;

/// When the copy [`retention`] describes is made.
pub enum Retention {
    /// Beside the writing of the cache.
    Beside(bald_relink_strategy::Beside<'static>),
    /// By the input context's deferred work.
    Deferred(Box<Deferred>),
}

/// Prints what fails beside the link, or writes it to the `outcome` of a
/// process started for one request.
#[derive(Clone, Copy)]
pub struct Reporter<'a> {
    pub color: bool,
    pub outcome: Option<&'a std::path::Path>,
}

impl Reporter<'_> {
    pub fn rollback_output(self, transaction: OutputTransaction) {
        if let Err(error) = transaction.rollback() {
            self.boundary_error(ErrorKind::Environment, error.context("cannot clean up failed output"));
        }
    }

    pub fn boundary_error(self, default_kind: ErrorKind, error: impl Into<anyhow::Error>) {
        CliFailure::categorized(default_kind, error).with_color(self.color).report(self.outcome);
    }
}

/// A fast relink commits cache state as it publishes. When the invocation
/// then fails, that state must not certify the output for the next link.
pub fn disown_failed_commit(cache: bald_input_cache_state::CacheCommit<'_>) {
    if bald_input_cache_state::fast_relink_committed(cache.read()) {
        bald_input_cache_store::disown_output_best_effort(cache);
    }
}

/// Successful forked links reach this point after stdout/stderr and the
/// parent-completion pipe have been closed. Cleanup must remain off the
/// caller-visible path, and there is deliberately no channel left to report it.
pub fn remove_file_after_success(path: &std::path::Path) {
    bald_output_stage::cleanup::discard(path);
}

/// GNU ld's `--force-exe-suffix`: once the output is closed, an output whose
/// name does not end in `.exe` or `.dll` (any case) is also copied to the
/// name with `.exe` appended; the output itself stays. The copy is written as
/// a plain new file (ldmain.c opens it with `fopen (dst, "wb")`), so a new
/// copy is not made executable.
fn copy_with_exe_suffix(output: &std::path::Path) -> anyhow::Result<()> {
    use anyhow::Context as _;
    let name = output.as_os_str();
    let bytes = name.as_encoded_bytes();
    let suffix = bytes.len().checked_sub(4).map(|start| &bytes[start..]);
    if suffix.is_some_and(|suffix| suffix.eq_ignore_ascii_case(b".exe") || suffix.eq_ignore_ascii_case(b".dll")) {
        return Ok(());
    }
    let mut copy = name.to_owned();
    copy.push(".exe");
    let mut source = std::fs::File::open(output)
        .with_context(|| format!("unable to open for source of copy `{}'", output.display()))?;
    let mut destination = std::fs::File::create(&copy)
        .with_context(|| format!("unable to open for destination of copy `{}'", copy.display()))?;
    std::io::copy(&mut source, &mut destination).with_context(|| format!("error writing file `{}'", copy.display()))?;
    Ok(())
}
