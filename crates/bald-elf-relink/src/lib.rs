use anyhow::{Context as _, Result};
use bald_args_common::IcfArg;
use bald_args_elf::{DebugCompress, ElfArgs, LinkArgs};
use bald_fast_relink_plan::{FastPatchPlan, FastRelinkMiss, FastVerdict};
use bald_fast_relink_probe::{
    cached_fast_relink_with_routes, cached_fast_relink_within, cached_null_relink, renames_are_name_free,
};
use bald_input_cache_patch::PatchPlan;
use bald_input_cache_state as input_cache;
use bald_input_load::InputContext;
use bald_output_io::OutputTransaction;
use bald_relink_artifact::map::{self, Map};
use bald_timing::{Timer, report};

mod ctf;
mod gdb;
mod icf;
mod names;
mod unmoved;

pub struct Plan<'cmd> {
    lazy: Option<Box<bald_relink_lazy_patch::Patch>>,
    verdict: FastVerdict,
    map: Option<Map>,
    mode: bald_output_io::OutputMode,
    endbr: Option<bald_elf_incr_endbr::Pending>,
    errata: Option<bald_elf_incr_errata::patch::Pending>,
    code_session: Option<std::sync::Arc<bald_relink_reuse::Session>>,
    replace: Option<bald_elf_replace_relink::Attempt<'cmd>>,
}

pub fn cached<'cmd>(par: &bald_par::Par, context: &InputContext<'_>, args: &LinkArgs<'cmd, '_>) -> Plan<'cmd> {
    let cache = context.cache_read();
    let mut retry = None;
    let replaced = unmoved::Replaced::new(cache);
    let (mut verdict, lazy) = match bald_relink_lazy_patch::prepare(par, cache, args) {
        None => (prove(par, cache, args, &mut retry, &replaced), None),
        // (`prove` checks the renames of the others, and a lazy patch has none.)
        Some(Ok(bald_relink_lazy_patch::Proved::Null(plan))) => (name_free(cache, FastVerdict::Null(plan)), None),
        Some(Ok(bald_relink_lazy_patch::Proved::Patch(patch))) => (FastVerdict::Null(Default::default()), Some(patch)),
        Some(Err(reason)) => (FastVerdict::Full(reason), None),
    };
    let renamed = match &verdict {
        FastVerdict::Null(plan) => plan.rename.as_ref(),
        FastVerdict::Patch(plan) => plan.cache.rename.as_ref(),
        FastVerdict::Full(_) => None,
    };
    if !args.elf.linking.ld_lld
        && let Some(rename) = renamed
        && ctf::prepare(context, &rename.renamed).is_err()
    {
        verdict = FastVerdict::Full(FastRelinkMiss::InputProofFailed);
    }
    verdict = names::prepare(cache, verdict);
    if let FastVerdict::Patch(plan) = &mut verdict
        && !args.elf.linking.ld_lld
        && bald_elf_ctf::relink::prepare(par, context, &mut plan.output).is_err()
    {
        verdict = FastVerdict::Full(FastRelinkMiss::PatchProofFailed);
    }
    if let FastVerdict::Patch(plan) = &mut verdict {
        plan.output.lld = args.elf.linking.ld_lld;
    }
    // The objects a re-placing patch laid out are found by name: its state
    // takes the new ones, which only the re-placing route writes.
    if let FastVerdict::Null(plan) = &verdict
        && plan.rename.is_some()
        && bald_elf_replace_relink::active(cache)
        && !bald_elf_replace_names::Renames::of(plan.rename.as_ref()).is_empty()
    {
        verdict = FastVerdict::Full(FastRelinkMiss::PatchProofFailed);
    }
    // In GNU mode the rewrite request belongs only to the x86-64 emulation.
    // The output tells: a changed input may be an archive. If it cannot be
    // read, preparing the rewrite declines the patch.
    let rewrite_endbr = args.elf.linking.z_flags.cet.rewrite_endbr
        && (args.elf.linking.ld_lld
            || matches!(verdict, FastVerdict::Patch(_))
                && output_machine(cache).is_none_or(|machine| machine == bald_elf_types::EM_X86_64));
    let transforms = &args.elf.optimization;
    let code_session = (matches!(&verdict, FastVerdict::Patch(_))
        && !args.elf.output_kind.is_relocatable()
        && (rewrite_endbr || transforms.fix_cortex_a53_843419 || transforms.fix_cortex_a53_835769))
        .then(|| bald_relink_reuse::Session::open_proven(cache, bald_relink_reuse::ReuseStore::Elf))
        .flatten();
    // All native code transforms must extend the same authenticated root.
    // A component cannot replace another component's updates with its own tree.
    let mut code_tree =
        code_session.as_ref().and_then(|session| bald_relink_state_map::Tree::new(session, cache.loaded()?.code_root));
    if let FastVerdict::Patch(plan) = &mut verdict
        && plan.output.files.iter().any(|file| !file.protected_tails.is_empty())
        && !((transforms.fix_cortex_a53_843419 || transforms.fix_cortex_a53_835769)
            && code_tree.as_ref().is_some_and(|tree| bald_elf_incr_errata::tails::prove(cache, plan, tree)))
    {
        verdict = FastVerdict::Full(FastRelinkMiss::PatchProofFailed);
    }
    let mut endbr = None;
    if rewrite_endbr
        && !args.elf.output_kind.is_relocatable()
        && let FastVerdict::Patch(plan) = &mut verdict
    {
        endbr = code_session.as_ref().zip(code_tree.as_mut()).and_then(|(session, tree)| {
            bald_elf_incr_endbr::prepare(
                cache,
                plan,
                session.clone(),
                tree,
                transforms.branch_to_branch,
                !args.elf.layout.gc_sections && args.common.icf == IcfArg::None,
            )
        });
        if endbr.is_none() {
            verdict = FastVerdict::Full(FastRelinkMiss::LandingPadState);
        }
    }
    if let FastVerdict::Patch(plan) = &verdict
        && plan.output.files.iter().any(|file| !file.route_changes.is_empty())
    {
        verdict = FastVerdict::Full(FastRelinkMiss::LandingPadState);
    }
    let mut errata = None;
    if !args.elf.output_kind.is_relocatable()
        && (args.elf.optimization.fix_cortex_a53_843419 || args.elf.optimization.fix_cortex_a53_835769)
        && let FastVerdict::Patch(plan) = &mut verdict
    {
        let options = bald_elf_incr_errata::patch::Options {
            page: args.elf.optimization.fix_cortex_a53_843419,
            multiply: args.elf.optimization.fix_cortex_a53_835769,
            adr: args.elf.optimization.fix_cortex_a53_843419_adr,
        };
        let attempt = code_tree
            .as_mut()
            .ok_or(bald_elf_incr_errata::patch::Miss::State)
            .and_then(|tree| bald_elf_incr_errata::patch::prepare(cache, plan, options, tree));
        match attempt {
            Ok(pending) => errata = Some(pending),
            Err(miss) => {
                use bald_elf_incr_errata::patch::Miss;
                verdict = FastVerdict::Full(match miss {
                    Miss::State => FastRelinkMiss::ErratumState,
                    Miss::Proof => FastRelinkMiss::ErratumProof,
                    Miss::Capacity => FastRelinkMiss::ErratumCapacity,
                });
            }
        }
    }
    if let FastVerdict::Patch(plan) = &mut verdict
        && let Some(tree) = code_tree
        && let Some(loaded) = cache.loaded()
    {
        plan.cache.code_root = (tree.root() != loaded.code_root).then_some(tree.root());
    }
    // After a re-placing patch, the in-place patch's records describe
    // another image: a later edit is re-placed or linked in full, but for
    // one that changes only what no patch has moved (`unmoved`), in a link
    // that keeps no record of the code beside it.
    let recorded = rewrite_endbr
        || transforms.fix_cortex_a53_843419
        || transforms.fix_cortex_a53_835769
        || args.common.map_file.is_some();
    if let FastVerdict::Patch(plan) = &verdict
        && bald_elf_replace_relink::active(cache)
        && (recorded || !unmoved::holds(&replaced, plan))
    {
        verdict = FastVerdict::Full(FastRelinkMiss::PatchProofFailed);
    }
    let mut map = None;
    if let Some(path) = &args.common.map_file
        && !matches!(verdict, FastVerdict::Full(_))
    {
        map = map::load(par, cache, path).and_then(|map| match &verdict {
            FastVerdict::Null(plan) if plan.rename.is_none() => Some(map),
            FastVerdict::Patch(plan) if plan.cache.rename.is_none() => {
                bald_elf_relink_map::rewrite(&map.into_bytes(path)?, plan).map(Map::Copy)
            }
            FastVerdict::Full(_) | FastVerdict::Null(_) | FastVerdict::Patch(_) => None,
        });
        if map.is_none() {
            verdict = FastVerdict::Full(FastRelinkMiss::MapNeedsRebuild);
        }
    }
    let replace = match bald_elf_replace_relink::prepare(par, context, args, &verdict, retry) {
        Ok(attempt) => Some(attempt),
        Err(Some(reason)) if args.common.stats => {
            report(format_args!("bald: incremental re-place not tried: {reason}"));
            None
        }
        Err(_) => None,
    };
    if matches!(verdict, FastVerdict::Full(_)) && replace.is_none() {
        bald_relink_artifact::forget(context);
    }
    Plan {
        lazy,
        verdict,
        endbr,
        errata,
        code_session,
        replace,
        map,
        mode: if args.elf.output_kind.is_relocatable() {
            bald_output_io::OutputMode::Regular
        } else {
            bald_output_io::OutputMode::Executable
        },
    }
}

/// `verdict`, unless the output can depend on the name of an input that it renames.
fn name_free(cache: input_cache::CacheRead<'_>, verdict: FastVerdict) -> FastVerdict {
    if renames_are_name_free(&verdict, cache.chroot()) {
        verdict
    } else {
        FastVerdict::Full(FastRelinkMiss::InputProofFailed)
    }
}

/// The machine of the little-endian image that a patch would change.
#[cold]
fn output_machine(cache: input_cache::CacheRead<'_>) -> Option<u16> {
    let file = bald_input_cache_io::open_regular::<false>(cache.output_path()?).ok()?;
    let mut header = [0; 20];
    bald_input_cache_io::read_exact_at(&file, &mut header, 0).ok()?;
    (header[5] == bald_elf_types::ELFDATA2LSB).then(|| u16::from_le_bytes([header[18], header[19]]))
}

#[expect(clippy::wildcard_enum_match_arm)]
fn prove<'arg: 'r, 'link: 'r, 'r>(
    par: &bald_par::Par,
    cache: input_cache::CacheRead<'link>,
    args: &LinkArgs<'_, 'arg>,
    retry: &mut Option<bald_fast_relink_cache::retry::ReplaceRetry<'link, 'r>>,
    replaced: &unmoved::Replaced<'_>,
) -> FastVerdict {
    let verdict = if args.elf.dynamic.version_exports_section.is_some() {
        // Discarded .exports bytes determine visibility and version metadata.
        // Reject both byte patches and re-placement when their input changes.
        cached_null_relink(par, cache, &args.common.inputs, FastRelinkMiss::InputProofFailed).into()
    } else if args.elf.diagnostics.debug_names {
        cached_null_relink(par, cache, &args.common.inputs, FastRelinkMiss::PatchProofFailed).into()
    } else if bald_elf_replace_relink::active(cache) {
        // After a re-placing patch few edits are patched in place
        // (`unmoved`): the proof of one is made only of the few bytes such
        // an edit changes, and of more only that nothing changed.
        let routes = args.elf.linking.z_flags.cet.rewrite_endbr && !args.elf.output_kind.is_relocatable();
        let declined =
            |check: &bald_fast_relink_plan::input::FileCheck<'_>, data: &[u8]| replaced.declines(check, data);
        match cached_fast_relink_within::<{ unmoved::MOST }>(par, cache, &args.common.inputs, routes, retry, &declined)
        {
            FastVerdict::Full(
                FastRelinkMiss::InspectionBytePolicy { .. } | FastRelinkMiss::InspectionFilePolicy { .. },
            ) => cached_null_relink(par, cache, &args.common.inputs, FastRelinkMiss::PatchProofFailed).into(),
            verdict => verdict,
        }
    } else {
        cached_fast_relink_with_routes(
            par,
            cache,
            &args.common.inputs,
            args.elf.linking.z_flags.cet.rewrite_endbr && !args.elf.output_kind.is_relocatable(),
        )
    };
    match name_free(cache, verdict) {
        FastVerdict::Patch(plan) => match declined(args, &plan) {
            Some(miss) => FastVerdict::Full(miss),
            None => FastVerdict::Patch(plan),
        },
        verdict => verdict,
    }
}

/// Why a link with these options does not take `plan`, though its inputs allow it, if it does not.
fn declined(args: &LinkArgs<'_, '_>, plan: &FastPatchPlan) -> Option<FastRelinkMiss> {
    let (elf, output) = (args.elf, &plan.output);
    if unpatched_tables(elf, output) {
        return Some(FastRelinkMiss::PatchProofFailed);
    }
    // Startup partitions use the profile, symbol identities and section
    // sizes. Only the fixed-layout proof can preserve that order.
    let order = &elf.optimization.balanced_order;
    if order.enabled()
        && (output.resizes()
            || output.files.iter().any(|file| {
                file.symbol_sizes_changed
                    || file.member_drifts.is_some()
                    || order.uses_content()
                        && file.drifts(|_, name, flags| {
                            let code = flags & bald_elf_types::SHF_EXECINSTR != 0;
                            bald_balanced_partition::sections::content_input(order, code, || {
                                order.group(name).is_some()
                            })
                        })
            }))
    {
        return Some(FastRelinkMiss::OrderingInputsChanged);
    }
    if rethreads(elf, output) {
        return Some(FastRelinkMiss::PatchProofFailed);
    }
    if refolds(args, plan) {
        return Some(FastRelinkMiss::FoldingInputsChanged);
    }
    if recompresses(elf, output) {
        return Some(FastRelinkMiss::CompressedOutputChanged);
    }
    if reindexes(args, plan) {
        return Some(FastRelinkMiss::GdbIndexChanged);
    }
    if stale_fields(elf, output) {
        return Some(FastRelinkMiss::PatchProofFailed);
    }
    None
}

fn unpatched_tables(elf: &ElfArgs, output: &PatchPlan) -> bool {
    elf.layout.android_packed_relocs
        || elf.diagnostics.debug_names
        // Partial links copy unresolved relocation fields. Size drift also
        // changes emitted symbols and relocation offsets, so it needs
        // partial-output metadata repair rather than final-image transplants.
        || (elf.output_kind.is_relocatable() && output.resizes())
}

/// A changed jump edge can leave unchanged callers threaded through
/// yesterday's destination. Ordinary body edits preserve this proof.
fn rethreads(elf: &ElfArgs, output: &PatchPlan) -> bool {
    elf.optimization.branch_to_branch && output.files.iter().any(|file| file.branches_changed)
}

/// Identical code folding is decided by section contents.
fn refolds(args: &LinkArgs<'_, '_>, plan: &FastPatchPlan) -> bool {
    args.common.icf != IcfArg::None && !icf::unchanged(plan)
}

/// Allocated input bodies cannot enter compressed output sections.
/// Use member-composed facts rather than an option-wide prohibition.
fn recompresses(elf: &ElfArgs, output: &PatchPlan) -> bool {
    (!elf.layout.compress_rules.is_empty() && output.files.iter().any(|file| file.facts().non_alloc_content()))
        || (elf.layout.compress_debug != DebugCompress::None
            && (elf.output_kind.is_relocatable() || output.changes_debug_sections()))
}

/// A patch rewrites changed sections but not the index built from them.
fn reindexes(args: &LinkArgs<'_, '_>, plan: &FastPatchPlan) -> bool {
    args.elf.diagnostics.gdb_index && gdb::changed(plan, args)
}

/// A patch re-relocates changed sections, writing addends back into
/// dynamic-relocation places, cannot move a section that stopped being
/// all zeros out of BSS, nor the emitted relocations past a resize.
/// (riscv64's default is safe: it relocates no riscv64 section.)
fn stale_fields(elf: &ElfArgs, output: &PatchPlan) -> bool {
    elf.layout.content.zero_to_bss
        || elf.layout.content.apply_dynamic_relocs == Some(false)
        || (elf.optimization.emit_relocs && output.resizes())
}

#[expect(clippy::too_many_arguments, reason = "Completes the fast-relink inputs with optional map output")]
pub fn complete(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    cache: input_cache::CacheCommit<'_>,
    plan: Plan<'_>,
    output: &std::path::Path,
    map: Option<&std::path::Path>,
    transaction: &OutputTransaction,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    stats: bool,
    timer: &mut Timer,
) -> Option<Result<()>> {
    if let Some(lazy) = plan.lazy {
        let warnings = lazy.warnings().to_vec();
        match lazy.apply(par, cache, output, transaction) {
            Ok(()) => {
                for warning in warnings {
                    diagnostics.replay_warning(&warning);
                }
                if stats {
                    report(format_args!("bald: relink strategy: lazy data patch; cold output retained"));
                }
                timer.phase("patch-link");
                return Some(Ok(()));
            }
            Err(error) => {
                let _ = transaction.discard(output);
                if stats {
                    report(format_args!("bald: lazy patch declined: {error}"));
                }
                cache.read().recover();
                return None;
            }
        }
    }
    if let Some(attempt) = plan.replace {
        match bald_elf_replace_relink::run(par, attempt, context, cache, output, transaction, diagnostics, timer) {
            Ok(()) => return Some(Ok(())),
            Err(reason) => {
                // What the attempt cost before the full link.
                timer.phase("replace-declined");
                if stats {
                    report(format_args!("bald: incremental re-place declined: {reason}"));
                }
            }
        }
    }
    let null = matches!(&plan.verdict, FastVerdict::Null(_));
    if !null && map.is_some() {
        map::before_patch(cache.read());
    }
    let result = bald_fast_relink::complete_fast_relink_mode(
        par,
        cache,
        plan.verdict,
        output,
        transaction,
        plan.mode,
        diagnostics,
        stats,
        timer,
    );
    let Some(result) = result else {
        // The output restored for a patch that was then refused is written
        // over like any other: its pages are in memory, where a fresh file's
        // are yet to be made.
        cache.read().recover();
        return None;
    };
    Some(result.and_then(|()| {
        let mut code_changed = false;
        if let Some(pending) = plan.endbr {
            if stats {
                report(format_args!("bald: incremental landing-pads: checked {} heads", pending.checked_heads()));
            }
            let _ = pending.record();
            code_changed = true;
        }
        if let Some(pending) = plan.errata {
            if stats {
                report(format_args!("bald: incremental errata: scanned {} bytes", pending.checked_bytes()));
            }
            code_changed |= pending.changed();
        }
        if code_changed && let Some(session) = plan.code_session {
            session.save();
        }
        if let Some(map) = map {
            let retained = plan.map.context("the recorded map became unavailable")?;
            map::replay(par, context, (output, map), retained, null, transaction)?;
        }
        if null {
            bald_elf_replace_verified::preserve_null(par, cache);
        }
        Ok(())
    }))
}
