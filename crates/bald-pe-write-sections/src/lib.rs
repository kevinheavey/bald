use anyhow::Result;
use bald_coff::CoffObject;
use bald_pe_comdat::comdat_info_noting;
use bald_pe_comdat_select::{Leaders, select_with_displaced};
use bald_pe_icf_types::folds::Folds;
use bald_pe_section_gc::gc::{self, GcOptions};
use bald_pe_section_icf::{IcfOptions, addrsig, icf};
use bald_pe_section_plan::{CallGraphOptions, DefaultMerges, SectionPlan, attributes::Overrides};
use rayon::prelude::*;
const PARALLEL_COMDAT_MIN_SECTIONS: usize = 32 * 1024;
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the section-planning inputs")]
pub fn plan_with_security_timed<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    gc: Option<GcOptions<'_>>,
    icf: IcfOptions<'_>,
    discovery: bald_pe_section_discovery::DiscoveryOptions,
    slotted: Option<&rustc_hash::FxHashSet<String>>,
    (call_graph, entry, attributes, names): (CallGraphOptions<'_>, &str, &Overrides<'a>, bald_coff::Names<'a>),
    phase: &mut dyn FnMut(&str),
) -> Result<SectionPlan<'a>> {
    let total_sections: usize = objects.iter().map(|object| object.sections.len()).sum();
    // The roles, and the name IDs of the leaders that have them.
    let classify = |object: &'a CoffObject<'a>| {
        let ids = names.and_then(|names| object.name_ids(names.table()));
        let mut leaders = Vec::new();
        let roles = comdat_info_noting(object, |section, symbol| {
            if let Some(&id) = ids.and_then(|ids| ids.get(symbol)) {
                leaders.push((section as u32, id));
            }
        });
        roles.map(|roles| (roles, leaders))
    };
    let (mut comdat_info, leaders): (Vec<_>, Vec<_>) =
        if total_sections >= PARALLEL_COMDAT_MIN_SECTIONS && rayon::current_num_threads() > 1 {
            let classified: Vec<Result<_>> = par.iter(objects).map(classify).collect();
            classified.into_iter().collect::<Result<_>>()?
        } else {
            objects.iter().map(classify).collect::<Result<_>>()?
        };
    let leaders = names.map(|names| Leaders { ids: &leaders, names });
    phase("pe-comdat-info");
    let mut warnings = Vec::new();
    let mut gnu_warnings = Vec::new();
    let (mut comdat_kept, displaced) = if discovery.gnu_ld {
        (
            bald_pe_comdat_select::select_comdats_gnu(
                par,
                objects,
                &comdat_info,
                leaders,
                discovery.force_multiple.then_some(&mut warnings),
                &mut gnu_warnings,
            )?,
            Vec::new(),
        )
    } else {
        select_with_displaced(
            par,
            objects,
            &mut comdat_info,
            leaders,
            (discovery.mingw, discovery.msvc_ltcg),
            discovery.force_multiple.then_some(&mut warnings),
        )?
    };
    warnings.extend(gnu_warnings);
    phase("pe-comdat-select");
    // What selection kept, to tell collected COMDATs from rejected ones.
    let selected = gc.is_some().then(|| par.iter(&comdat_kept).cloned().collect::<Vec<_>>());
    // On sparse graphs even a mask hit can cost more than walking the
    // reachable edges. Only fingerprint graphs with more edges than nodes.
    let gc_key = icf
        .reuse
        .zip(gc)
        .filter(|_| {
            objects.iter().flat_map(|o| &o.sections).map(|s| usize::from(s.number_of_relocations)).sum::<usize>()
                > total_sections
        })
        .map(|(_, options)| {
            bald_pe_section_reuse::key::<false>(
                par,
                objects,
                &comdat_info,
                &comdat_kept,
                None,
                format!("{options:?}").as_bytes(),
            )
        });
    let mut definitions = if let Some((session, key)) = icf.reuse.zip(gc_key)
        && let Some(kept) = bald_pe_section_reuse::load_masks(session, key, objects)
    {
        comdat_kept = kept;
        None
    } else {
        let definitions = gc
            .map(|options| gc::retain_reachable(par, objects, &comdat_info, &mut comdat_kept, options, phase))
            .transpose()?;
        if let Some((session, key)) = icf.reuse.zip(gc_key) {
            bald_pe_section_reuse::record_masks(session, key, &comdat_kept);
        }
        definitions
    };
    let referred = definitions.as_mut().and_then(|definitions| definitions.referred.take());
    phase("pe-gc");
    // GNU i386 keeps an import trampoline an export names.
    let export_targets: Vec<&[u8]> = if discovery.gnu_ld {
        icf.exports
            .iter()
            .filter(|export| !export.is_forwarder())
            .map(|export| export.target_name().as_slice())
            .collect()
    } else {
        Vec::new()
    };
    let folds = if icf.mode.enabled() {
        let unique = addrsig::constraints(par, objects, &comdat_info, &comdat_kept, icf, names)?;
        let entry_thunks =
            if discovery.arm64ec { bald_pe_arm64ec_thunks::folding_thunks(objects, &comdat_kept)? } else { Vec::new() };
        let key = icf.reuse.map(|_| {
            let mut policy = icf.policy();
            for &(function, (thunk, value)) in &entry_thunks {
                for input in [function, thunk] {
                    policy.extend_from_slice(&(input.object().index() as u64).to_le_bytes());
                    policy.extend_from_slice(&(input.section().index() as u64).to_le_bytes());
                }
                policy.extend_from_slice(&value.to_le_bytes());
            }
            bald_pe_section_reuse::key::<true>(par, objects, &comdat_info, &comdat_kept, unique.as_deref(), &policy)
        });
        bald_pe_section_reuse::folds(icf.reuse, key.unwrap_or_default(), objects, || {
            icf::fold_reusing(
                par,
                objects,
                &comdat_info,
                &comdat_kept,
                definitions,
                unique.as_deref(),
                phase,
                icf,
                &entry_thunks,
            )
        })
    } else {
        drop(definitions);
        Folds::default()
    };
    phase("pe-icf");
    if discovery.verbose {
        bald_pe_verbose::sections(objects, &comdat_info, (selected.as_deref(), &comdat_kept), &folds);
    }
    let mut discovered = bald_pe_section_discovery::discover(
        par,
        objects,
        &comdat_kept,
        selected.as_deref(),
        &folds,
        &export_targets,
        discovery,
    );
    for input in displaced {
        discovered.placements[input.object().index()][input.section().index()].local_only = true;
    }
    phase("pe-section-discovery");
    discovered.contributions = bald_pe_section_order::order(
        par,
        objects,
        &discovered.placements,
        &folds,
        (discovered.contributions, &discovered.long_names),
        call_graph,
        phase,
    )?;
    let mut roots = Vec::new();
    if discovery.guard_cf {
        roots.extend(icf.exports.iter().filter_map(|r| r.local_target()));
        roots.push(entry.as_bytes());
        if icf.export_all {
            for object in objects {
                roots.extend(
                    object
                        .symbols
                        .iter()
                        .filter(|s| s.storage_class == 2 && s.section_number > 0)
                        .map(|s| object.symbol_name(s))
                        .filter(|name| icf.filter.allows(&object.name, name)),
                );
            }
        }
    }
    let mut plan = bald_pe_section_placement::place_with_roots(
        par,
        objects,
        discovered,
        comdat_info,
        folds,
        (discovery.guard_cf, &roots, names, discovery.arm64ec),
        (
            match (discovery.lld_link, discovery.mingw_names) {
                (_, true) => DefaultMerges::MinGw,
                (true, false) => DefaultMerges::Msvc,
                (false, false) => DefaultMerges::None,
            },
            attributes,
        ),
        slotted,
    )?;
    plan.externals.referred = referred;
    if discovery.warn_multiple {
        // Ahead of what placement reported (`/MERGE` conflicts).
        warnings.append(&mut plan.warnings);
        plan.warnings = warnings;
    }
    Ok(plan)
}
