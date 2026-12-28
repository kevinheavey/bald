use anyhow::{Context, Result, ensure};
use bald_coff::CoffObject;
use bald_pe_image_layout::symbols::{Symbols, resolve_with_synthetics};
use bald_pe_image_section_layout as layout;
use bald_pe_write_plan::{Def, PeOptions};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use bald_script_sections::Command;

mod walk;
pub fn place(prepared: &mut Prepared<'_>, objects: &[CoffObject<'_>], opts: &PeOptions) -> Result<()> {
    let Some(script) = &opts.script_sections else {
        return Ok(());
    };
    ensure!(!opts.icf.enabled(), "PE scripts with ICF need script-aware folding");
    bald_pe_script_synthetic::place(prepared, objects, opts)?;
    if prepared.script_outputs.iter().all(Option::is_none) {
        return Ok(());
    }
    // A script can put data after the commons it does not name.
    let commons = prepared.symbols.script_commons.iter().filter_map(|common| Some(common.elsewhere?.0));
    for out in commons.chain(prepared.symbols.common_out).filter(|&out| prepared.script_outputs.contains(&Some(out))) {
        prepared.outsecs[out.index()].initialized_size = None;
    }
    let mut membership = vec![0u8; prepared.outsecs.len()];
    for id in &prepared.order {
        membership[id.index()] = 1;
    }
    if script.inserts.is_empty() {
        let mut order = Vec::new();
        for id in prepared.script_outputs.iter().copied().flatten() {
            if membership[id.index()] == 1 {
                membership[id.index()] = 2;
                order.push(id);
            }
        }
        for &id in &prepared.order {
            if membership[id.index()] == 1 {
                membership[id.index()] = 2;
                order.push(id);
            }
        }
        prepared.order = order;
    } else {
        let ids = &prepared.script_outputs;
        for (insert, range) in script.insert_groups() {
            let group: Vec<_> = range.filter_map(|i| ids[i]).filter(|id| membership[id.index()] == 1).collect();
            if group.is_empty() {
                continue;
            }
            for id in &group {
                membership[id.index()] = 2;
            }
            let anchor = prepared.out_index.get(insert.anchor_bytes()).copied();
            ensure!(
                anchor.is_none_or(|anchor| membership[anchor.index()] != 2),
                "PE INSERT cannot anchor a section to itself"
            );
            prepared.order.retain(|id| membership[id.index()] != 2);
            let at = if let Some(at) = prepared.order.iter().position(|id| Some(*id) == anchor) {
                at + usize::from(insert.after())
            } else {
                let rank = bald_pe_section_plan::rank(insert.anchor_bytes(), opts.image.machine)
                    .context("PE INSERT anchor section does not exist")?;
                prepared
                    .order
                    .iter()
                    .position(|id| {
                        bald_pe_section_plan::rank(&prepared.outsecs[id.index()].name, opts.image.machine)
                            .is_some_and(|next| next > rank)
                    })
                    .unwrap_or(prepared.order.len())
            };
            for id in &group {
                membership[id.index()] = 1;
            }
            prepared.order.splice(at..at, group);
        }
    }
    Ok(())
}
pub fn layout<'a>(
    par: &bald_par::Par,
    prepared: &mut Prepared<'a>,
    pe_offset: usize,
    reuse: Option<&bald_relink_reuse::Session>,
    opts: &PeOptions,
    objects: &'a [CoffObject<'a>],
) -> Result<layout::ImageLayout> {
    // Windows refuses an image with a gap between its sections. So a section
    // aligned past /ALIGN (COFF allows 8192) raises the alignment of them all.
    // Images with smaller pages are mapped in one piece, with their gaps.
    if prepared.sect_align >= 0x1000 && opts.script_sections.is_none() && opts.section_starts.is_empty() {
        let sections = prepared.order.iter().map(|id| &prepared.outsecs[id.index()]);
        let strictest = sections.filter(|section| section.size != 0).map(|section| section.align).max();
        prepared.sect_align = prepared.sect_align.max(strictest.unwrap_or(0));
    }
    let mut result = layout::place_sections_at(prepared, pe_offset, reuse, &opts.section_starts, &[], opts.image.base)?;
    let Some(script) = &opts.script_sections else {
        return Ok(result);
    };
    let assignments = script.commands().iter().flat_map(Command::assignments);
    let provides: Vec<_> = assignments.filter(|a| a.provide).map(|a| a.name.as_bytes()).collect();
    // Only script links pay for convergence. Every pass resolves symbols from
    // the previous placement, then sizes inputs and symbols with one evaluator.
    for _ in 0..prepared.outsecs.len().saturating_add(2).max(8) {
        let imports = bald_pe_image_layout::symbols::import_addresses(prepared);
        let mut provided = Vec::new();
        let mut symbols = resolve_with_synthetics(par, objects, opts, prepared, |symbols| {
            bald_pe_gnu_symbols::define_all(par, symbols, objects, prepared, &imports, opts);
            provided.extend(
                provides
                    .iter()
                    .filter(|&&name| !symbols.definitions.contains_key(name) && !symbols.absolutes.contains_key(name)),
            );
            Ok(())
        })?;
        // In the image, a PROVIDE comes before what a weak reference falls back to.
        for name in provided {
            symbols.definitions.remove(name);
            symbols.absolutes.remove(name);
        }
        let program = walk::run::<false>(prepared, objects, opts, (&symbols, &imports), result.headers_size)?;
        let mut changed = !program.grown.is_empty();
        for id in program.grown {
            prepared.outsecs[id.index()].align = prepared.sect_align;
        }
        for (kind, id, off, size) in program.tables {
            match kind {
                0 => {
                    changed |= prepared.runtime_pseudo_reloc != Some((id, off, size));
                    prepared.runtime_pseudo_reloc = Some((id, off, size));
                }
                1 => {
                    changed |= prepared.edata_offset != off;
                    prepared.edata_offset = off;
                }
                2 => {
                    changed |= prepared.script_reloc != Some((id, off, size));
                    prepared.script_reloc = Some((id, off, size));
                }
                _ => {
                    changed |=
                        prepared.debug_plan.as_ref().is_some_and(|plan| plan.out != id || plan.directory_off != off);
                    bald_pe_script_synthetic::move_debug(&mut prepared.debug_plan, id, off);
                }
            }
        }
        for (oi, si, off) in program.offsets {
            changed |= std::mem::replace(&mut prepared.placements[oi][si].off, off) != off;
        }
        if program.commons.iter().any(Option::is_some) {
            prepared.symbols.common_spans.clear();
            // An output section that the script does not describe keeps its commons as they are.
            let named = prepared.symbols.common_out.is_some_and(|out| prepared.script_outputs.contains(&Some(out)));
            for (common, off) in prepared.symbols.script_commons.iter_mut().zip(program.commons) {
                if let Some((_, old)) = &mut common.elsewhere {
                    let off = off.unwrap_or(*old);
                    changed |= std::mem::replace(old, off) != off;
                    continue;
                }
                let unnamed = prepared.symbols.common_place.get(common.name).copied().filter(|_| !named);
                let off = off.or(unnamed).context("PE script left a common symbol unplaced")?;
                changed |= prepared.symbols.common_place.insert(common.name, off) != Some(off);
                prepared.symbols.common_spans.push((off, common.size));
            }
            prepared.symbols.common_spans.sort_unstable();
        }
        let thunks: rustc_hash::FxHashMap<_, _> = program.thunks.into_iter().collect();
        for thunk in prepared.arm64_range_thunks.values_mut() {
            if let Some(&off) = thunks.get(&(thunk.out, thunk.off)) {
                changed |= std::mem::replace(&mut thunk.off, off) != off;
            }
        }
        if let Some(base) = program.import_thunks {
            changed |= std::mem::replace(&mut prepared.thunk_base, base) != base;
        }
        for (id, (size, alignment)) in program.sizes {
            changed |= prepared.outsecs[id.index()].align != alignment;
            prepared.outsecs[id.index()].align = alignment;
            changed |= prepared.outsecs[id.index()].size != size;
            prepared.outsecs[id.index()].size = size;
        }
        let mut starts_by_id = program.starts;
        let before: Vec<_> = prepared.outsecs.iter().map(|s| s.rva).collect();
        starts_by_id.retain(|&(id, address)| {
            let kept = prepared.order.contains(&id);
            if !kept {
                // `ADDR` and the section's own dot read it.
                let section = &mut prepared.outsecs[id.index()];
                section.rva = address.saturating_sub(opts.image.base);
                if section.align >= prepared.sect_align {
                    section.rva = section.rva.next_multiple_of(prepared.sect_align);
                }
            }
            kept
        });
        result =
            layout::place_sections_at(prepared, pe_offset, None, &opts.section_starts, &starts_by_id, opts.image.base)?;
        if !changed && prepared.outsecs.iter().map(|s| s.rva).eq(before) {
            // Statements such as `. = ALIGN(8);` can leave a section empty.
            // GNU ld drops it; its header would repeat the next address.
            let Prepared { order, outsecs, script_outputs, .. } = prepared;
            let kept = order.len();
            order.retain(|id| outsecs[id.index()].size != 0 || !script_outputs.contains(&Some(*id)));
            if order.len() == kept {
                return Ok(result);
            }
            for section in outsecs.iter_mut().filter(|section| section.size == 0) {
                section.number = None;
            }
        }
    }
    anyhow::bail!("PE script section addresses do not converge")
}
pub fn define<'a>(
    symbols: &mut Symbols<'a>,
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    opts: &'a PeOptions,
    headers: u64,
) -> Result<()> {
    let Some(script) = &opts.script_sections else {
        return Ok(());
    };
    // With no named assignments there is nothing to publish into the symbol
    // table. The final write walk still validates expressions and assertions.
    if !script.commands().iter().any(|command| match command {
        Command::Assign(a) => !a.is_dot(),
        Command::Output(o) => {
            o.body.iter().any(|body| matches!(body, bald_script_sections::SecCommand::Assign(a) if !a.is_dot()))
        }
        Command::Discard(_) | Command::Assert(..) => false,
    }) {
        return Ok(());
    }
    let imports = bald_pe_image_layout::symbols::import_addresses(prepared);
    let program = walk::run::<true>(prepared, objects, opts, (symbols, &imports), headers)?;
    for assignment in program.assignments {
        if assignment.provide
            && (symbols.definitions.contains_key(assignment.name) || symbols.absolutes.contains_key(assignment.name))
        {
            continue;
        }
        symbols.override_input(assignment.name);
        symbols.absolutes.remove(assignment.name);
        symbols.unresolved.remove(assignment.name);
        if let Some(out) = assignment.out.filter(|_| assignment.value >= opts.image.base) {
            symbols.replace_definition(assignment.name, Def::synthetic(assignment.value - opts.image.base, out));
        } else {
            symbols.definitions.remove(assignment.name);
            symbols.absolutes.insert(assignment.name, assignment.value);
        }
    }
    Ok(())
}
pub fn write(
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    opts: &PeOptions,
    symbols: &Symbols<'_>,
    headers: u64,
) -> Result<()> {
    if opts.script_sections.is_none() {
        return Ok(());
    }
    let imports = bald_pe_image_layout::symbols::import_addresses(prepared);
    let program = walk::run::<true>(prepared, objects, opts, (symbols, &imports), headers)?;
    ensure!(program.grown.is_empty(), "PE script sections grew after layout");
    for (out, offset, bytes) in program.data {
        let out = &prepared.outsecs[out.index()];
        if out.raw_size() == 0 {
            continue;
        }
        ensure!(offset + bytes.len() as u64 <= out.raw_size(), "PE script data is outside section storage");
        let offset = usize::try_from(out.file_off + offset)?;
        file.get_mut(offset..offset + bytes.len())
            .context("PE script generated data exceeds image")?
            .copy_from_slice(&bytes);
    }
    Ok(())
}
pub(crate) struct Assignment<'a> {
    name: &'a [u8],
    value: u64,
    out: Option<OutputSectionId>,
    provide: bool,
}
