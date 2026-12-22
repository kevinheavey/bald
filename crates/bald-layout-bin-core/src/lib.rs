#![forbid(unsafe_code)]

mod gnu_text;
mod parallel;
mod serial;
use anyhow::Result;
use bald_arithmetic::Pow2Alignment;
use bald_input_storage::LinkStorage;
use bald_input_types::FileRef;
use bald_layout_bin_classify::PreClass;
use bald_layout_bin_merge_dedup::Prescanned;
use bald_layout_bin_types::{BinCore, options::BinOptions};
use bald_layout_placement::Deletions;

/// Offset of an input (or a packed chunk) and the following section cursor.
#[inline]
fn place(cursor: u64, align: Pow2Alignment, advance: u64) -> Result<(u64, u64), &'static str> {
    let offset = align.checked_align_up(cursor).ok_or("output section alignment overflows u64")?;
    let end = offset.checked_add(advance).ok_or("output section size overflows u64")?;
    Ok((offset, end))
}

#[expect(
    clippy::large_enum_variant,
    reason = "single-use phase handoff preserves inline ownership; this enum is never collected"
)]
pub enum MergePreparation<'a, 'link> {
    Deduplicated(Prescanned<'link>),
    Deferred,
    Pipeline { loaded_indices: &'a [usize], scans: &'a bald_layout_bin_merge_scan::MergePipeline<'link> },
    Skip,
}
#[expect(clippy::too_many_arguments, reason = "the binning phase boundary has eight independent narrow inputs")]
pub fn bin_core<'link>(
    par: &bald_par::Par,
    diagnostics: Option<&bald_args_diagnostics::Diagnostics>,
    storage: &'link LinkStorage,
    cache: bald_input_cache_state::CacheRecorder<'link>,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    opts: BinOptions<'_>,
    deletions: &Deletions,
    pre: Option<PreClass<'link>>,
    prescanned: Option<MergePreparation<'_, 'link>>,
) -> Result<BinCore<'link>> {
    let orphan_discard;
    let (discarded, pre, prescanned) = if opts.orphan_policy.discard()
        && !opts.mode.lld()
        && opts.script.is_none_or(|script| !script.owns_addresses())
    {
        orphan_discard =
            bald_layout_orphan_diagnostics::default_discard(files, opts.mode.relocatable(), discarded, opts.script);
        (orphan_discard.as_slice(), None, None)
    } else {
        (discarded, pre, prescanned)
    };
    // The classification pre-pass gathers the same contracts while it has
    // each header and name in cache; a second walk only re-misses them.
    let settled = opts.script.is_none() && pre.as_ref().is_some_and(|pre| pre.contracts_agree(par, opts.naming()));
    if opts.mode.lld() && !settled {
        bald_elf_section_contracts::validate_lld(
            par,
            files,
            discarded,
            opts.script,
            opts.mode.relocatable(),
            opts.keep_text_section_prefix,
            opts.mode.merge_sections(),
            diagnostics,
        )?;
    }
    let total_sections: usize = files.iter().map(|object| object.sections.len()).sum();
    let parallel = bald_performance_policy::merge::PRODUCTION.parallel_bin(total_sections);
    let unique = opts.unique.is_some() || opts.orphan_policy.unique();
    let mbind = !opts.mode.lld() && files.iter().any(|file| file.section_features.has_gnu_mbind());
    let mut core = if !opts.mode.relocatable() && parallel && !unique && !mbind {
        match (prescanned, pre) {
            (prescanned @ (None | Some(MergePreparation::Pipeline { .. })), Some(pre)) => {
                let pipeline = match prescanned {
                    Some(MergePreparation::Pipeline { loaded_indices, scans }) => Some((loaded_indices, scans)),
                    _ => None,
                };
                let deferred = Some(MergePreparation::Deferred);
                let (core, ps) = par.join(
                    |par| parallel::bin(par, storage, cache, files, discarded, opts, deletions, Some(&pre), deferred),
                    |par| {
                        bald_layout_bin_merge_dedup::prescan_merge_with(
                            par, storage, cache, files, &pre, pipeline, discarded,
                        )
                    },
                );
                let mut core = core?;
                let ps = ps?;
                let inputs = &core.merge_inputs;
                core.prescanned = Some(ps.reconcile(par, storage, cache, files, inputs, opts.naming())?);
                Ok(core)
            }
            (prescanned, pre) => {
                parallel::bin(par, storage, cache, files, discarded, opts, deletions, pre.as_ref(), prescanned)
            }
        }
    } else {
        let mut core = if files.last().is_some_and(|file| file.common_storage.is_some()) {
            serial::bin::<true>(par, storage, files, discarded, opts, deletions)?
        } else {
            serial::bin::<false>(par, storage, files, discarded, opts, deletions)?
        };
        if let Some(MergePreparation::Deduplicated(ps)) = prescanned {
            core.prescanned = Some(ps.reconcile(par, storage, cache, files, &core.merge_inputs, opts.naming())?);
        }
        Ok(core)
    }?;
    if opts.zero_to_bss && opts.script.is_none() {
        bald_layout_zero_to_bss::split_nobits(&mut core, files, deletions);
    }
    Ok(core)
}

#[cfg(test)]
mod tests {
    use super::{Pow2Alignment, place};

    #[test]
    fn placement_checks_padding_and_size_separately() {
        let align = Pow2Alignment::new(8).unwrap();
        assert_eq!(place(3, align, 0), Ok((8, 8)));
        assert_eq!(place(8, align, 13), Ok((8, 21)));
        assert_eq!(place(u64::MAX - 7, align, 7), Ok((u64::MAX - 7, u64::MAX)));
        assert_eq!(place(u64::MAX - 6, align, 0), Err("output section alignment overflows u64"));
        assert_eq!(place(u64::MAX - 7, align, 8), Err("output section size overflows u64"));
    }
}
