use anyhow::Result;
use bald_fast_relink_commit as commit;
use bald_input_cache_state::CacheCommit;
use bald_output_io::OutputTransaction;
use bald_output_patch::patch_output_beside;
use bald_timing::Timer;
use std::io::Write as _;

use bald_fast_relink_plan::FastVerdict;

/// Finish a null/patch verdict, or return `None` to try structural replanning.
#[expect(clippy::too_many_arguments, reason = "the link's `Par` joins the inputs it already took")]
pub fn complete_fast_relink(
    par: &bald_par::Par,
    cache: CacheCommit<'_>,
    verdict: FastVerdict,
    output_path: &std::path::Path,
    output_transaction: &OutputTransaction,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    stats: bool,
    timer: &mut Timer,
) -> Option<Result<()>> {
    complete_fast_relink_mode(
        par,
        cache,
        verdict,
        output_path,
        output_transaction,
        bald_output_io::OutputMode::Executable,
        diagnostics,
        stats,
        timer,
    )
}

#[expect(clippy::too_many_arguments, reason = "Adds an output mode to the shared fast-relink completion inputs")]
pub fn complete_fast_relink_mode(
    par: &bald_par::Par,
    cache: CacheCommit<'_>,
    verdict: FastVerdict,
    output_path: &std::path::Path,
    output_transaction: &OutputTransaction,
    mode: bald_output_io::OutputMode,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    stats: bool,
    timer: &mut Timer,
) -> Option<Result<()>> {
    // GNU ld repeats some warnings on every link; the full link kept them.
    let replay = |warnings: &[String]| {
        for text in warnings {
            diagnostics.replay_warning(text);
        }
    };
    match verdict {
        FastVerdict::Null(plan) => match commit::commit_null(par, cache, &plan) {
            Ok(()) => {
                replay(&plan.warnings);
                bald_input_cache_state::set_recent_fast_relink_best_effort(cache, true);
                timer.phase("null-link");
                Some(Ok(()))
            }
            // The output vanished after the proof (another link writing it
            // renamed it aside): nothing was published, so link in full.
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                if stats {
                    let _ = writeln!(std::io::stderr(), "bald: null link declined: {error}");
                }
                None
            }
            Err(error) => Some(Err(error.into())),
        },
        FastVerdict::Patch(plan) => {
            // Published before the cache commit stats the output by name.
            let beside = cache.read().cache_path();
            let proved = |file: &std::fs::File| bald_input_cache_state::holds_loaded_output(cache.read(), file);
            let patched =
                patch_output_beside(par, output_path, &plan.output, output_transaction, mode, beside, &proved)
                    .and_then(|dirty| {
                        bald_input_cache_store::settle_written(cache, output_transaction.resolve(output_path));
                        output_transaction.publish(par).map(|()| dirty)
                    });
            if patched.is_err() {
                // Staged and possibly torn: a full link starts it afresh.
                let _ = output_transaction.discard(output_path);
            }
            match patched {
                Ok(dirty) => {
                    if let Some(digests) = bald_input_cache_state::output_digests(cache.read()) {
                        digests.note_patched(par, output_path, &dirty);
                    }
                    replay(&plan.cache.warnings);
                    commit::commit_patch(par, cache, &plan);
                    // Broad patches can cost more than a full link. Leave
                    // them in measured payback learning; localized and null
                    // links retain the hint that skips policy I/O.
                    let measured = cache.read().loaded().is_some_and(|loaded| {
                        loaded.incremental
                            && plan.output.files.len() >= 128
                            && plan.output.files.len().saturating_add(1) >= loaded.index.len()
                    });
                    bald_input_cache_state::set_recent_fast_relink_best_effort(cache, !measured);
                    timer.phase("patch-link");
                    Some(Ok(()))
                }
                Err(error) => {
                    if stats {
                        let _ = writeln!(std::io::stderr(), "bald: patch declined: {error}");
                    }
                    None
                }
            }
        }
        FastVerdict::Full(reason) => {
            if matches!(
                reason,
                bald_fast_relink_plan::FastRelinkMiss::InspectionBytePolicy { .. }
                    | bald_fast_relink_plan::FastRelinkMiss::InspectionFilePolicy { .. }
            ) {
                bald_input_cache_state::veto_replan(cache.read());
                if stats {
                    let _ = writeln!(
                        std::io::stderr(),
                        "bald: relink strategy: full rebuild; changed-input budget, cache refresh retained"
                    );
                }
            } else if stats && matches!(reason, bald_fast_relink_plan::FastRelinkMiss::ResizeCountPolicy { .. }) {
                let _ = writeln!(
                    std::io::stderr(),
                    "bald: relink strategy: structural replan; resized-input patch budget, cached work retained"
                );
            }
            if stats {
                let _ = writeln!(std::io::stderr(), "bald: fast relink declined: {reason}");
            }
            None
        }
    }
}
