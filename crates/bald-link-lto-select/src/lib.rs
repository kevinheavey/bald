//! Select archive IR before claiming and retain unclaimed native fat members.
mod arrivals;
pub mod reports;
pub mod wrapping;
use anyhow::Result;
use bald_input_load::InputContext;
use bald_input_types::RawInput;
use bald_link_lto_plugin::{module_name, runtime::ArchiveSelection};
use bald_lto_symbols::references::script_positions;
use rustc_hash::FxHashMap;
#[expect(clippy::too_many_arguments)]
pub fn select_archive_ir<'link>(
    input_context: &InputContext<'link>,
    raw: Vec<RawInput<'link>>,
    roots: bald_resolve_extract_types::Roots<'_>,
    globs: Option<(&[String], usize)>,
    index_options: &[String],
    plugin_path: Option<&str>,
    tracing: (&[String], Option<&mut bald_elf_reports::symbol_trace::Deferred>),
    report: (
        bool,
        Option<&bald_args_diagnostics::Diagnostics>,
        &mut Option<Box<bald_lto_extraction_history::History<'link>>>,
    ),
) -> Result<(Vec<RawInput<'link>>, Option<ArchiveSelection>, Vec<bald_link_lto_plugin::fat::Pending<'link>>)> {
    let (trace, trace_output) = tracing;
    if !raw.iter().any(|unit| matches!(unit, RawInput::Lto(_)))
        || !raw.iter().any(|unit| matches!(unit, RawInput::Member(_)) || matches!(unit, RawInput::Lto(lto) if lto.lazy))
    {
        if !trace.is_empty() {
            let ir: Vec<_> = raw.iter().map(|u| matches!(u, RawInput::Lto(_))).collect();
            bald_par::temp_root(|par| {
                bald_elf_reports::symbol_trace::observe(
                    par,
                    &raw,
                    &vec![true; raw.len()],
                    trace,
                    &roots,
                    Some(&ir),
                    trace_output,
                )
            });
        }
        if report.0 {
            *report.2 = Some(Box::new(bald_lto_extraction_history::History::capture(
                input_context.storage(),
                &raw,
                vec![true; raw.len()],
                Vec::new(),
            )));
        }
        return Ok((raw, None, Vec::new()));
    }
    let Some(selected) = bald_par::temp_root(|par| {
        bald_link_lto_plugin::runtime::select(
            par,
            input_context,
            &raw,
            roots,
            plugin_path,
            report.0 || roots.ld_lld && bald_lto_index::skipped::enabled(index_options),
            globs,
        )
    })?
    else {
        return Ok((raw, None, Vec::new()));
    };
    let selection = selected.selection;
    if report.0 {
        let mut history = bald_lto_extraction_history::History::capture(
            input_context.storage(),
            &raw,
            selection.live.clone(),
            selected.why,
        );
        if let Some(diagnostics) = report.1 {
            history.warn(&raw, diagnostics);
        }
        history.start_compaction();
        *report.2 = Some(Box::new(history));
    }
    if !trace.is_empty() {
        let ir: Vec<_> = raw.iter().map(|u| matches!(u, RawInput::Lto(_))).collect();
        bald_par::temp_root(|par| {
            bald_elf_reports::symbol_trace::observe(par, &raw, &selection.live, trace, &roots, Some(&ir), trace_output)
        });
    }
    let mut extracted = vec![0; raw.len()];
    for (order, &member) in selection.order.iter().enumerate() {
        extracted[member] = order as u32 + 1;
    }
    let index_order = (!selection.order.is_empty() || roots.ld_lld && bald_lto_index::skipped::enabled(index_options))
        .then(|| {
            bald_link_lto_generated::index_order::ranks(
                &raw,
                &selection.load_at,
                &extracted,
                selection.load_order.as_deref(),
            )
        });
    let mut kept = Vec::with_capacity(raw.len());
    let mut kept_selection = ArchiveSelection {
        index_order: index_order.as_ref().map(|_| Vec::new()),
        runtime: wrapping::keep_libcall_wrappers(selected.runtime, roots.wrap),
        catalog: None,
        script_positions: None,
        script_provided: selection.script_provided,
        script_definitions: selection.script_definitions,
        after_plugin: Vec::new(),
        load_at: Vec::new(),
        live: Vec::with_capacity(raw.len()),
        extracted: Vec::with_capacity(raw.len()),
    };
    let mut pending_fat = Vec::new();
    let (mut claimed_members, mut positions) = (FxHashMap::default(), vec![None; raw.len()]);
    for (index, ((unit, live), extracted)) in raw.into_iter().zip(selection.live).zip(extracted).enumerate() {
        // Only selected members are claimed. GNU ld also hands the plugin
        // members it only inspected for a COMMON upgrade (GNU ld PR 32083), so
        // LTO linked code the same link without LTO leaves out.
        if live
            && let RawInput::Lto(member) = &unit
            && member.archive_name_len != 0
        {
            match claimed_members.entry((member.name, member.archive_offset)) {
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert((member.data, kept.len()));
                }
                std::collections::hash_map::Entry::Occupied(entry) if member.lazy && entry.get().0 == member.data => {
                    // A repeated archive selects the same physical member again:
                    // keep the first claim's position and promote its selection.
                    let first = entry.get().1;
                    if live && !kept_selection.live[first] {
                        kept_selection.live[first] = true;
                        kept_selection.extracted[first] = extracted;
                    }
                    continue;
                }
                std::collections::hash_map::Entry::Occupied(_) => {}
            }
        }
        if live || !matches!(&unit, RawInput::Lto(lto) if lto.lazy) {
            positions[index] = Some(kept.len());
            if selected.after_plugin.contains(&index) {
                kept_selection.after_plugin.push(kept.len());
            }
            kept.push(unit);
            kept_selection.live.push(live);
            kept_selection.extracted.push(extracted);
            if let Some(order) = &mut kept_selection.index_order {
                order.push(index_order.as_ref().unwrap()[index]);
            }
        } else if !roots.ld_lld
            && let RawInput::Lto(unit) = &unit
            && !bald_input_scan::is_bitcode(unit.data)
        {
            pending_fat.push(bald_link_lto_plugin::fat::Pending { position: kept.len(), unit });
        } else {
            if bald_lto_index::skipped::enabled(index_options)
                && let RawInput::Lto(unit) = unit
            {
                bald_lto_index::skipped::emit(
                    &module_name(unit.name, unit.archive_name_len, unit.archive_offset, roots.ld_lld),
                    index_options,
                    roots.ld_lld && unit.archive_name_len != 0,
                )?;
            }
            continue;
        }
        if let Some(history) = report.2.as_mut() {
            history.record_read(index);
        }
    }
    kept_selection.load_at = arrivals::remap_arrivals(&selection.load_at, &positions);
    kept_selection.script_positions = script_positions(roots.expressions, &positions);
    kept_selection.catalog = selected.catalog.and_then(|catalog| catalog.remapped(&positions));
    Ok((kept, Some(kept_selection), pending_fat))
}
