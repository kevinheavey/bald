//! Collect MEMORY exhaustion diagnostics through the whole layout walk.
use anyhow::Result;
use bald_address_domains::Lma;
use bald_script_symbol_types::snapshots::Region;
use bald_script_symbol_types::snapshots::{LoadAnchor, LoadTracking, Overlay};

#[derive(Default)]
pub struct RegionChecks {
    exhausted: Vec<bool>,
    /// Each with its region, for the check of the final layout.
    failures: Vec<(usize, String)>,
}
impl RegionChecks {
    /// Match GNU's first failing section per region, then report final totals.
    fn check(&mut self, region: &Region, index: usize, section: &[u8]) {
        let end = u128::from(region.origin) + u128::from(region.length);
        if u128::from(region.cursor) <= end {
            return;
        }
        if self.exhausted.len() <= index {
            self.exhausted.resize(index + 1, false);
        }
        if !self.exhausted[index] {
            self.exhausted[index] = true;
            let section = String::from_utf8_lossy(section);
            self.failures.push((index, format!("section `{section}' will not fit in region `{}'", region.name)));
        }
    }
    pub fn place(
        &mut self,
        region: &mut Region,
        index: usize,
        section: &[u8],
        (address, size): (u64, u64),
        (advances, overlay, lld): (bool, bool, bool),
    ) -> Result<()> {
        // A start below the region may be provisional (an address that
        // reads a later symbol): report it with the final pass's failures.
        if !lld && address < region.origin {
            let section = String::from_utf8_lossy(section);
            let message = format!("address {address:#x} of section `{section}' is not within region `{}'", region.name);
            self.failures.push((index, message));
        }
        if advances {
            // The region continues after this section, wherever it was put,
            // as in GNU ld: LLD kept the highest end seen so far, so a
            // section placed below an earlier one reported a spurious
            // overflow (LLD #47197).
            // LLD's region also grows by a section placed outside it (below
            // it: ITCM at 0 in FLASH), from wherever its cursor stands.
            let inside = (region.origin..=region.origin.saturating_add(region.length)).contains(&address);
            region.cursor = if lld && !inside {
                region.cursor.max(address).saturating_add(size)
            } else {
                address.saturating_add(size).max(if overlay { region.cursor } else { 0 })
            };
        } else if !lld {
            region.cursor = region.cursor.max(address);
        }
        self.check(region, index, section);
        Ok(())
    }
}
/// Refuse a section outside its MEMORY region, or a region with more than it
/// holds. RISC-V and LoongArch relaxation can shrink a provisional overflow:
/// they are checked only after the final layout has applied its deletions.
pub fn check_spent(regions: &[bald_layout_script_types::MemoryRegionUsage]) -> Result<()> {
    let misplaced = regions.iter().flat_map(|region| region.misplaced.iter().cloned());
    // Usage wraps where the last section is below its region, which is told.
    let below = |r: &bald_layout_script_types::MemoryRegionUsage| r.origin.checked_add(r.used).is_none();
    let overflows = (regions.iter())
        .filter(|r| r.used > r.length && (r.misplaced.is_empty() || !below(r)))
        .map(|r| format!("region `{}' overflowed by {} bytes", r.name, r.used - r.length));
    let failures: Vec<_> = misplaced.chain(overflows).collect();
    if !failures.is_empty() {
        return Err(bald_error::settled_layout("linker script: ", failures.join("\n").as_bytes()));
    }
    Ok(())
}

impl RegionChecks {
    /// What the regions hold, with the failures if a later layout may mend
    /// them. GNU noinhibit-exec preserves a failing image for inspection.
    pub fn finish(
        self,
        regions: &[Region],
        defer: bool,
        script: &bald_script_sections::Sections,
    ) -> Result<Vec<bald_layout_script_types::MemoryRegionUsage>> {
        let failed = !self.failures.is_empty();
        let usage = spent(regions, self.failures);
        if failed && !defer {
            match check_spent(&usage) {
                Err(error) if script.noinhibit_exec && !script.lld => script.lazy_warnings.push_once(error.to_string()),
                result => result?,
            }
        }
        Ok(usage)
    }
    pub fn assigned(
        &mut self,
        regions: &mut [Region],
        index: Option<usize>,
        output: &bald_layout_merge_types::OutputSection,
        lld: bool,
        overlay: bool,
    ) -> Result<()> {
        use bald_elf_types::{SHF_ALLOC, SHF_TLS, SHT_NOBITS};
        if let Some(index) = index.filter(|_| lld || output.flags & SHF_ALLOC != 0 || output.allocated_script_inputs())
        {
            self.place(
                &mut regions[index],
                index,
                &output.name,
                // LLD gives non-SHF_ALLOC sections (at 0) no region to grow.
                (output.addr, if output.flags & SHF_ALLOC != 0 || !lld { output.size } else { 0 }),
                // `.tbss` takes no address space after it, as in GNU ld: LLD
                // moved the region past it (LLD #80336).
                (!(output.flags & SHF_TLS != 0 && output.sh_type == SHT_NOBITS), overlay, lld),
            )?;
        }
        Ok(())
    }
}

/// No explicit or attribute-selected MEMORY region can hold a loadable output.
#[cold]
pub fn missing(inputs: &bald_layout_script_state::PassInputs<'_>, section: &[u8]) -> Result<()> {
    let message = format!("no memory region specified for loadable section `{}`", String::from_utf8_lossy(section));
    if inputs.check_sections {
        return Err(bald_error::invalid_invocation(format!("linker script: {message}")));
    }
    inputs.layout.sections.lazy_warnings.push_once(message);
    Ok(())
}

/// Partial LLD keeps MEMORY expressions but ignores placement memberships.
pub fn declared_in(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    regions: &[Region],
    output: &bald_script_sections::OutputSection,
) -> Result<Option<usize>> {
    if inputs.relocatable && inputs.lld {
        return Ok(None);
    }
    bald_layout_script_state::declared_region(inputs.layout.sections, regions, output)
}

/// GNU ld gives a description with no inputs or `AT>` region (which would
/// be its VMA region too) its default region until a pass's dot advance
/// allocates it; its attributes then pick a region.
pub fn gnu_default(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    regions: &[Region],
    output: &bald_script_sections::OutputSection,
    section: &bald_layout_merge_types::OutputSection,
) -> bool {
    !inputs.lld
        && !regions.is_empty()
        && output.region.is_none()
        && output.addr.is_none()
        && output.lma_region.is_none()
        && !section.inputs.any()
        && inputs.previous_sections.get(&section.name[..]).is_none_or(|previous| !previous.allocated)
}

/// The first MEMORY filter matching an allocated or memory-eligible output.
pub fn implicit_region(
    script: &bald_script_sections::Sections,
    regions: &[Region],
    output: &bald_layout_merge_types::OutputSection,
    memory_eligible: bool,
) -> anyhow::Result<Option<usize>> {
    use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_NOBITS};
    use bald_script_decls::Contents;
    if regions.is_empty() || output.flags & SHF_ALLOC == 0 && !memory_eligible {
        return Ok(None);
    }
    let description = || script.commands().get(output.script_index()?)?.output();
    let made_by_data = || description().is_some_and(bald_script_sections::OutputSection::made_by_data);
    let Some(name) = script.implicit_region(
        output.flags & SHF_WRITE != 0,
        output.flags & SHF_ALLOC != 0,
        output.flags & SHF_EXECINSTR != 0,
        match output.sh_type {
            SHT_NOBITS => Contents::Nobits,
            _ if !script.lld && !output.inputs.any() && made_by_data() => Contents::DataCommands,
            _ => Contents::Initialized,
        },
    ) else {
        return Ok(None);
    };
    bald_layout_script_state::region_index(script, regions, name).map(Some)
}

/// Find an orphan's preceding declared output region in script order, else
/// the region its attributes select (`implicit`). A section with no script
/// anchor (a positional script's default-owned one) takes that region before
/// the current one, as GNU's lang_memory_default does.
fn orphan_region(
    script: &bald_script_sections::Sections,
    regions: &[Region],
    (hosts, live): (&[usize], impl Fn(usize) -> bool),
    anchor: Option<i64>,
    (current, implicit): (Option<usize>, Option<usize>),
) -> Result<Option<usize>> {
    let Some(anchor) = anchor else {
        return Ok(implicit.or(current));
    };
    let Ok(anchor) = usize::try_from(anchor) else {
        // GNU groups a loaded note orphan ahead of a first note statement
        // it sorts before, and the orphan takes that statement's region.
        // Any other orphan with no anchor goes by its attributes.
        let first = hosts.first().and_then(|&index| script.commands()[index].output());
        let first = first.filter(|output| !script.lld && output.name.as_bytes().starts_with(b".note"));
        let first = first.map(|output| bald_layout_script_state::declared_region(script, regions, output));
        return Ok(first.transpose()?.flatten().or(implicit));
    };
    let before = &hosts[..hosts.partition_point(|&index| index <= anchor)];
    Ok((before.iter().rev().find(|&&index| live(index)))
        .and_then(|&index| script.commands()[index].output())
        .map(|output| bald_layout_script_state::declared_region(script, regions, output))
        .transpose()?
        .flatten()
        .or(implicit))
}

/// Copy final MEMORY cursor usage without changing placement or diagnostics.
fn spent(regions: &[Region], failures: Vec<(usize, String)>) -> Vec<bald_layout_script_types::MemoryRegionUsage> {
    let mut usage: Vec<_> = (regions.iter())
        .map(|region| bald_layout_script_types::MemoryRegionUsage {
            name: region.name.clone(),
            origin: region.origin,
            length: region.length,
            // GNU ld wraps too when an explicit address is below the region.
            used: region.cursor.wrapping_sub(region.origin),
            misplaced: Vec::new(),
        })
        .collect();
    failures.into_iter().for_each(|(region, failure)| usage[region].misplaced.push(failure));
    usage
}

/// Nonempty allocated outputs other than TLS zero-fill need a MEMORY region.
pub fn needs_region(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    regions: &[Region],
    output: &bald_layout_merge_types::OutputSection,
) -> bool {
    use bald_elf_types::{SHF_ALLOC, SHF_TLS, SHT_NOBITS};
    use bald_script_sections::SecCommand;
    let script = inputs.layout.sections;
    // An unused PROVIDE keeps no LLD description; an activated one is retained.
    let kept = output.size != 0
        || script.holds_class(output.inputs.boundary(), output.script_index())
        || output.script_index().is_some_and(|ci| inputs.lld && inputs.empty_retention.keeps(script, ci))
        || bald_layout_script_types::output_description(script, output).is_some_and(|d| {
            (d.body.iter())
                .any(|c| !matches!(c, SecCommand::Input(_)) && !(inputs.lld && c.assign().is_some_and(|a| a.provide)))
        });
    !inputs.relocatable
        && (!regions.is_empty() || !inputs.lld && inputs.layout.sections.lazy_warnings.read_undeclared_region())
        && output.flags & SHF_ALLOC != 0
        && !(output.flags & SHF_TLS != 0 && output.sh_type == SHT_NOBITS)
        && kept
}

/// INSERT's LLD default layout resets an inherited LMA at the next orphan.
pub fn replay(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    (outputs, section): (&[bald_layout_merge_types::OutputSection], usize),
    (loads, dot): (&LoadTracking, &mut u64),
) -> Result<bool> {
    if let Some(command) = outputs[section].script_index() {
        *dot = insert_entry(inputs, outputs, command, *dot)?;
    }
    if trailing_insert_dot(inputs, outputs, section) {
        *dot = resume_default(inputs, outputs, section, *dot)?;
        return Ok(true);
    }
    let output = &outputs[section];
    let script = inputs.layout.sections;
    Ok(!script.regions().is_empty()
        || inputs.lld && script.insert().is_some() && output.is_nobits() && output.flags & bald_elf_types::SHF_TLS != 0
        || !inputs.lld
            && !inputs.injected_tails.is_empty()
            && output.name.as_ref() == b".bss"
            && output.script_index().is_none()
        || text_prefix(inputs, output)
        || !inputs.injected_tails.is_empty()
            && output.addr < *dot
            && !(output.is_nobits() && output.flags & bald_elf_types::SHF_TLS != 0)
        || output.script_index().is_some_and(|command| {
            script.command_owns_address(command)
                || bald_script_inserts::dot_owns_address(script, command)
                || !inputs.injected_tails.is_empty() && bald_script_inserts::relative_address(script, command)
        })
        || inputs.lld
            && script.insert().is_some()
            && loads.recent.first().copied().flatten().is_some_and(|(_, reset)| reset))
}

/// LLD starts a new virtual page at a default permission/LMA transition,
/// keeping the within-page cursor before applying the section's alignment.
pub fn insert_dot(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    loads: &LoadTracking,
    (outputs, section): (&[bald_layout_merge_types::OutputSection], usize),
    region: Option<usize>,
    dot: u64,
) -> Result<u64> {
    let script = inputs.layout.sections;
    if !inputs.lld || !loads.tracking() {
        return Ok(dot);
    }
    let output = &outputs[section];
    let description = bald_layout_script_types::output_description(script, output);
    if description.is_some_and(|output| output.has_fixed_addr()) {
        return Ok(dot);
    }
    let previous = loads.recent.get(bald_layout_script_types::region_slot(region)).copied().flatten();
    if script.insert().is_none() {
        return separate_page(inputs, (outputs, section), region, previous.map(|(id, _)| id as usize), dot);
    }
    let at = description.is_some_and(|output| output.at.is_some() || output.lma_region.is_some());
    let same_load = description
        .and_then(|output| output.lma_region.as_ref())
        .and_then(|name| {
            script.regions().iter().position(|region| region.name.as_bytes() == script.region_of(name.as_bytes()))
        })
        .is_some_and(|index| loads.previous.is_some_and(|(_, previous)| previous == Some(index)));
    if previous.is_some_and(|(previous, reset)| {
        new_load(inputs, &outputs[previous as usize], output) || !same_load && (at || reset)
    }) && !dot.is_multiple_of(inputs.layout.page)
    {
        return dot
            .checked_add(inputs.layout.page)
            .ok_or_else(|| bald_error::invalid_invocation("INSERT page alignment overflows the address space"));
    }
    Ok(dot)
}

/// Whether LLD ends the previous output's LOAD at `output`: a permission
/// change or a RELRO boundary.
fn new_load(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    previous: &bald_layout_merge_types::OutputSection,
    output: &bald_layout_merge_types::OutputSection,
) -> bool {
    let relro = inputs.layout.segments.lld.and_then(|segments| segments.relro);
    inputs.layout.segments.lld.map_or_else(
        || previous.perm() != output.perm(),
        |policy| policy.breaks(previous.perm_for(true), output.perm_for(true)),
    ) || !(output.is_nobits() && output.flags & bald_elf_types::SHF_TLS != 0)
        && relro.is_some_and(|now| {
            bald_layout_builtin_step::relro::in_relro_for(previous, now, true)
                != bald_layout_builtin_step::relro::in_relro_for(output, now, true)
        })
}

/// Whether the walk tracks the loaded outputs for [`insert_dot`]: LLD's
/// INSERT, and an LLD `SECTIONS` script without `PHDRS` for a demand-paged
/// dynamic image (shared object, PIE or dynamically linked executable).
pub fn tracks_loads(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    outputs: &[bald_layout_merge_types::OutputSection],
) -> bool {
    let script = inputs.layout.sections;
    inputs.lld
        && (script.insert().is_some()
            || !inputs.relocatable
                && !inputs.layout.headerless
                && inputs.layout.segments.paging == bald_layout_placement_rules::Paging::Demand
                && script.phdrs().is_empty()
                && script.regions().is_empty()
                && script.overrides().sections.is_empty()
                && forward_only(script)
                && outputs
                    .iter()
                    .any(|o| o.sh_type == bald_elf_types::SHT_DYNAMIC && o.flags & bald_elf_types::SHF_ALLOC != 0))
}

/// Whether the script only ever moves the location counter forward from
/// where its first output starts: no output has a fixed address and every
/// later `.` assignment is relative to `.`. Moving a LOAD up a page cannot
/// then run into an address the script fixed further on.
fn forward_only(script: &bald_script_sections::Sections) -> bool {
    use bald_script_expr::Expr;
    use bald_script_sections::Command;
    let relative = |e: &Expr| e.any(&|e| matches!(e, Expr::Dot | Expr::Align(None, _) | Expr::DataSegmentAlign(..)));
    let mut placed = false;
    script.commands().iter().all(|command| match command {
        Command::Output(output) => {
            placed = true;
            !output.has_fixed_addr()
        }
        Command::Assign(assign) => !placed || assign.name.as_bytes() != b"." || relative(&assign.expr),
        Command::Discard(_) | Command::Assert(..) => true,
    })
}

/// LLD packs a `SECTIONS` script's outputs back to back, so the LOAD a
/// permission change starts can begin on the page where the previous LOAD
/// ends. Each PT_LOAD maps whole pages, so the loader maps that page twice
/// and the later mapping's permissions win (see [`clobbers`]); glibc also
/// rejects a DSO whose LOADs all overlap its first page ("ELF load command
/// address/offset not page-aligned"). For a dynamic image, move such a
/// LOAD's first section to the next page with the same in-page offset
/// (LLD's own rule for images without a script), so its file offset stays
/// where it was. Explicit addresses, `--section-start`, regions and `AT`
/// keep the script's address.
/// Whether `output` starts a LOAD whose mapping of a page it shares with
/// `previous` would take away a permission `previous` needs: execute
/// permission gained or lost (code mapped without PROT_EXEC crashes on its
/// first instruction), or write permission lost by data that RELRO leaves
/// writable. Read-only data between RELRO sections keeps sharing its page,
/// as in LLD: the RELRO run's later mapping leaves the page writable for the
/// loader, and the RELRO `mprotect` makes it read-only in the end. Read-only
/// data ending the run does not: its mapping would take the write permission
/// before the loader relocates the RELRO bytes.
fn clobbers(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    previous: &bald_layout_merge_types::OutputSection,
    (outputs, section): (&[bald_layout_merge_types::OutputSection], usize),
) -> bool {
    use bald_elf_types::{PF_W, PF_X};
    let Some(lld) = inputs.layout.segments.lld else {
        return false;
    };
    let output = &outputs[section];
    let (lead, next) = (previous.perm_for(true), output.perm_for(true));
    let in_relro = |o, now| bald_layout_builtin_step::relro::in_relro_for(o, now, true);
    let relro = lld.relro.is_some_and(|now| {
        in_relro(previous, now)
            && (inputs.layout.order.iter())
                .skip_while(|id| id.index() != section)
                .any(|id| in_relro(&outputs[id.index()], now))
    });
    // The loader maps the shared page with the later LOAD's permissions:
    // only a lost one (code made non-executable, data read-only) breaks it.
    lld.breaks(lead, next) && (lead & !next & PF_X != 0 || lead & PF_W != 0 && next & PF_W == 0 && !relro)
}

fn separate_page(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    (outputs, section): (&[bald_layout_merge_types::OutputSection], usize),
    region: Option<usize>,
    previous: Option<usize>,
    dot: u64,
) -> Result<u64> {
    let script = inputs.layout.sections;
    let output = &outputs[section];
    let page = inputs.layout.page.max(1);
    let Some(previous) = previous.map(|previous| &outputs[previous]) else {
        return Ok(dot);
    };
    if region.is_some()
        || output.flags & bald_elf_types::SHF_ALLOC == 0
        || script.overrides().section(&output.name).is_some()
        || bald_layout_script_types::output_description(script, output)
            .is_some_and(|o| o.at.is_some() || o.lma_region.is_some() || o.region.is_some())
        || !clobbers(inputs, previous, (outputs, section))
    {
        return Ok(dot);
    }
    let end = previous.addr.saturating_add(previous.size);
    let Some(next) = end.checked_next_multiple_of(page) else {
        return Ok(dot);
    };
    if dot < previous.addr || dot >= next {
        return Ok(dot);
    }
    dot.checked_add(next - (dot - dot % page))
        .ok_or_else(|| bald_error::invalid_invocation("page-separated LOAD overflows the address space"))
}

/// The region a section of LLD's default layout continues: one a description
/// before it names. LLD passes on no region it chose by a section's flags.
fn default_hint(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    (regions, outputs): (&[Region], &[bald_layout_merge_types::OutputSection]),
    section: usize,
) -> Result<Option<usize>> {
    if outputs.is_empty() {
        return Ok(None);
    }
    let description = |id: bald_layout_merge_types::OutputSectionId| {
        bald_layout_script_types::output_description(inputs.layout.sections, outputs.get(id.index())?)
    };
    // One that OVERWRITE_SECTIONS describes without a region hands on the one before it.
    let hints = |id| {
        description(id).is_some_and(|o| !o.overwrite_orphan || !matches!(declared_in(inputs, regions, o), Ok(None)))
    };
    let hint = inputs.index.described_before(section, inputs.layout.order, hints);
    hint.and_then(description).map_or(Ok(None), |output| declared_in(inputs, regions, output))
}

/// Resolve an orphan using its pass anchor and current region cursor.
pub fn orphan_in(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    (regions, outputs): (&[Region], &[bald_layout_merge_types::OutputSection]),
    (section, current, implicit): (usize, Option<usize>, Option<usize>),
) -> Result<Option<usize>> {
    if inputs.relocatable && inputs.lld {
        return Ok(None);
    }
    let script = inputs.layout.sections;
    if script.lld && script.insert().is_some() {
        return Ok(default_hint(inputs, (regions, outputs), section)?.or(implicit));
    }
    // LLD's orphan continues the region of the last section it kept: an
    // empty description of input patterns alone is discarded (`isDiscardable`),
    // but not one a section class can still spill into.
    let any = !script.lld || outputs.is_empty();
    let by_command = inputs.layout.by_command;
    let sections = |command: usize| {
        let first = by_command.partition_point(|&(index, _)| index < command);
        by_command[first..].iter().take_while(move |&&(index, _)| index == command).map(|&(_, id)| &outputs[id])
    };
    let kept = |command: usize| {
        any || inputs.empty_retention.keeps(script, command)
            || script.commands()[command].output().is_some_and(|output| {
                (output.body.iter()).any(|item| {
                    !matches!(item, bald_script_sections::SecCommand::Input(_))
                        && !item.assign().is_some_and(|assignment| assignment.provide)
                })
            })
    };
    let live = |command: usize| {
        any || sections(command)
            .any(|o| o.inputs.any() || o.size != 0 || script.holds_class(o.inputs.boundary(), o.script_index()))
            || kept(command)
    };
    // An empty description without a section stays so for the whole pass.
    let host = |command: usize| {
        script.commands()[command].output().is_some_and(|output| {
            let known = |name| regions.iter().any(|r| r.name == script.region_of(name));
            !script.dropped(command)
                && !(script.lld && output.overwrite_orphan)
                && (!script.lld || output.region.as_deref().is_none_or(known))
                && (kept(command) || sections(command).next().is_some())
        })
    };
    let anchor = inputs.anchors.get(section).copied();
    if script.lld
        && *inputs.index.overwrite_regions.get_or_init(|| {
            script.commands().iter().any(|c| c.output().is_some_and(|o| o.overwrite_orphan && o.region.is_some()))
        })
    {
        let before = inputs.layout.order.iter().rev().skip_while(|id| id.index() != section).skip(1);
        let before = before.take_while(|id| inputs.anchors.get(id.index()).copied() == anchor);
        let described = before.filter_map(|id| outputs.get(id.index())?.script_index()).filter(|&ci| live(ci));
        let placed = described.filter_map(|ci| script.commands()[ci].output().filter(|output| output.overwrite_orphan));
        if let Some(region) = { placed }.find_map(|output| declared_in(inputs, regions, output).transpose()) {
            return region.map(Some);
        }
    }
    let hosts = inputs.index.hosts[usize::from(outputs.is_empty())]
        .get_or_init(|| (0..script.commands().len()).filter(|&command| host(command)).collect());
    orphan_region(script, regions, (hosts, live), anchor, (current, implicit))
}

/// The region a description names. An orphan, also one that only
/// `OVERWRITE_SECTIONS` describes, continues an earlier region.
pub fn region_in(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    (regions, outputs, current): (&[Region], &[bald_layout_merge_types::OutputSection], Option<usize>),
    section: bald_layout_merge_types::OutputSectionId,
    output: Option<&bald_script_sections::OutputSection>,
) -> Result<Option<usize>> {
    if let Some(output) = output {
        let declared = declared_in(inputs, regions, output)?;
        if declared.is_some() || !output.overwrite_orphan || regions.is_empty() {
            return Ok(declared);
        }
    }
    orphan_in(inputs, (regions, outputs), (section.index(), current, None))
}

/// The region of an orphan `--section-start` places: none for GNU; LLD's
/// continues the previous region, wherever it starts.
pub fn started_orphan_in(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    regions: &[Region],
    placement: (usize, Option<usize>, Option<usize>),
) -> Result<Option<usize>> {
    if inputs.lld { orphan_in(inputs, (regions, &[]), placement) } else { Ok(None) }
}

/// Bind a script dot using the same empty-output policy as region placement.
fn bind_dot(
    dots: &mut bald_script_symbol_types::offsets::DotSections,
    inputs: &bald_layout_script_state::PassInputs<'_>,
    outputs: &[bald_layout_merge_types::OutputSection],
    name: &[u8],
    context: Option<&bald_script_env::SectionRef>,
) -> bald_script_expr::eval::SymbolSection {
    dots.bind(
        name,
        context,
        outputs,
        |index| inputs.stripped_empty_section(index, &outputs[index]),
        |index, previous| inputs.empty_predecessor(index, outputs, previous),
    )
}

/// Capture assignment provenance after the frontend's stripped-output policy.
#[inline]
pub fn bind_value(
    dots: &mut bald_script_symbol_types::offsets::DotSections,
    inputs: &bald_layout_script_state::PassInputs<'_>,
    outputs: &[bald_layout_merge_types::OutputSection],
    placed: &[bool],
    name: &[u8],
    section: bald_script_expr::eval::SymbolSection,
    context: Option<&bald_script_env::SectionRef>,
) -> bald_script_expr::eval::SymbolSection {
    use bald_script_expr::eval::SymbolSection;
    match (inputs.stripped_reference(&section, outputs), section) {
        (Some(index), _) => {
            dots.finals.remove(name);
            let owner = bind_dot(dots, inputs, outputs, name, Some(&bald_script_env::SectionRef::Output(index as u32)));
            // Keep the measured base while pending names await a surviving owner.
            // Otherwise GNU reads this address as a body-relative scalar in aliases.
            if !inputs.lld && owner == SymbolSection::Dot {
                bald_script_symbol_types::offsets::dot_in(index)
            } else {
                owner
            }
        }
        (None, SymbolSection::Dot) => {
            let owner = bind_dot(dots, inputs, outputs, name, context);
            dots.defer = !inputs.lld;
            if !dots.defer {
                return owner;
            }
            // GNU evaluates the script with this value absolute; the owner
            // is the symbol table's (`ldexp_finalize_syms`).
            dots.finals.insert(name.to_vec(), owner);
            SymbolSection::Dot
        }
        (None, section) => {
            dots.finals.remove(name);
            bald_script_symbol_types::offsets::capture(section, outputs, placed, inputs.relocatable && inputs.lld)
        }
    }
}

/// Enter GNU's default alignment statements before an INSERT's leading commands.
pub fn insert_entry(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    outputs: &[bald_layout_merge_types::OutputSection],
    command: usize,
    dot: u64,
) -> Result<u64> {
    let script = inputs.layout.sections;
    if inputs.lld
        || inputs.layout.headerless
        || !matches!(inputs.layout.segments.paging, bald_layout_placement_rules::Paging::Demand)
    {
        return Ok(dot);
    }
    let Some((insert, range)) = bald_script_inserts::group_from(script, command) else {
        return Ok(dot);
    };
    let data_anchor = matches!(
        insert.anchor_bytes(),
        b".tdata"
            | b".tbss"
            | b".preinit_array"
            | b".init_array"
            | b".fini_array"
            | b".ctors"
            | b".dtors"
            | b".jcr"
            | b".data.rel.ro"
            | b".dynamic"
            | b".got"
            | b".got.plt"
            | b".data"
            | b".data1"
    );
    if insert.after() && !data_anchor && !matches!(insert.anchor_bytes(), b".rodata" | b".eh_frame") {
        return Ok(dot);
    }
    let order = inputs.layout.order;
    // Assignments alone land where the anchor's default description does.
    let anchor = || {
        let rank = bald_layout_insert_contract::default_order(insert.anchor_bytes(), 0, 0);
        order.iter().position(|id| {
            let output = &outputs[*id];
            let own = bald_layout_insert_contract::default_order(&output.name, output.flags, output.sh_type);
            output.script_index().is_none() && if insert.after() { own > rank } else { own >= rank }
        })
    };
    // GNU puts what goes BEFORE `.tdata` ahead of DATA_SEGMENT_ALIGN, after
    // the read-only description preceding it (`insert_os_after`).
    let alone = data_anchor
        && (insert.after() || insert.anchor_bytes() != b".tdata")
        && script.commands()[range.clone()].iter().all(|c| c.output().is_none());
    let places = inputs.index.command_places.get_or_init(|| {
        let mut places: Vec<_> =
            (order.iter().enumerate()).filter_map(|(at, id)| Some((outputs[*id].script_index()?, at))).collect();
        places.sort_unstable();
        places
    });
    let places = &places[places.partition_point(|&(ci, _)| ci < range.start)..];
    let own = places.iter().take_while(|(ci, _)| *ci < range.end).map(|&(_, at)| at).min();
    let Some(position) = own.or_else(|| alone.then(anchor).flatten()) else {
        return Ok(dot);
    };
    let previous = order[..position].iter().rev().map(|id| &outputs[*id]).find(|s| {
        s.size != 0
            && s.flags & bald_elf_types::SHF_ALLOC != 0
            && !(s.is_nobits() && s.flags & bald_elf_types::SHF_TLS != 0)
    });
    let address = previous.map_or(inputs.layout.base + inputs.headers_size, |s| s.addr + s.size);

    let transition = match insert.anchor_bytes() {
        b".text" => previous.is_none_or(|s| s.flags & bald_elf_types::SHF_EXECINSTR == 0),
        b".rodata" if !insert.after() => false,
        b".rodata" | b".eh_frame" => {
            inputs.layout.segments.separate_code
                && previous.is_some_and(|s| s.flags & bald_elf_types::SHF_EXECINSTR != 0)
        }
        _ if data_anchor => previous.is_none_or(|s| s.flags & bald_elf_types::SHF_WRITE == 0),
        _ => false,
    };
    if !transition {
        return Ok(dot);
    }
    let page = inputs.layout.page;
    let offset = if data_anchor && previous.is_some_and(|s| s.flags & bald_elf_types::SHF_EXECINSTR == 0) {
        address & (page - 1)
    } else {
        0
    };
    let start = address
        .checked_next_multiple_of(page)
        .and_then(|value| value.checked_add(offset))
        .ok_or_else(|| bald_error::invalid_invocation("INSERT default alignment overflows the address space"))?;
    // RELRO moves DATA_SEGMENT_ALIGN's base to the first writable section.
    let first = || {
        order[position..].iter().map(|id| &outputs[*id]).find(|s| {
            s.size != 0
                && s.flags & bald_elf_types::SHF_ALLOC != 0
                && !(s.is_nobits() && s.flags & bald_elf_types::SHF_TLS != 0)
        })
    };
    if alone
        && !script.z.norelro
        && let Some(first) = first()
    {
        // The group ends where that section starts, or each round would move both.
        let steps = script.commands()[range].iter().flat_map(|command| command.assignments());
        let advance = steps.fold(0, |sum: u64, step| sum.saturating_add(step.dot_step()));
        return Ok(if advance == 0 { first.addr } else { first.addr.saturating_sub(advance).max(start) });
    }
    Ok(start)
}

/// Replayed GNU INSERT statements may advance the next builtin description.
fn resume_default(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    outputs: &[bald_layout_merge_types::OutputSection],
    section: usize,
    dot: u64,
) -> Result<u64> {
    let output = &outputs[section];
    if text_prefix(inputs, output) {
        return Ok(dot);
    }
    if trailing_insert_dot(inputs, outputs, section) {
        let order = inputs.layout.order;
        let position = order.iter().position(|id| id.index() == section).unwrap();
        let previous = order[..position]
            .iter()
            .rev()
            .map(|id| &outputs[*id])
            .find(|s| s.size != 0 && s.flags & bald_elf_types::SHF_ALLOC != 0)
            .unwrap();
        let page = inputs.layout.page;
        if output.flags & bald_elf_types::SHF_WRITE != 0
            && previous.flags & bald_elf_types::SHF_WRITE == 0
            && output.addr / page > previous.addr / page
        {
            return dot
                .checked_next_multiple_of(page)
                .and_then(|v| v.checked_add(dot & (page - 1)))
                .ok_or_else(|| bald_error::invalid_invocation("INSERT default alignment overflows the address space"));
        }
        return Ok(dot);
    }
    Ok(output.addr)
}

/// Transfer a group's final dot statement to the following builtin output.
fn trailing_insert_dot(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    outputs: &[bald_layout_merge_types::OutputSection],
    section: usize,
) -> bool {
    let script = inputs.layout.sections;
    if inputs.lld || inputs.injected_tails.is_empty() || outputs[section].script_index().is_some() {
        return false;
    }
    let order = inputs.layout.order;
    let Some(position) = order.iter().position(|id| id.index() == section) else {
        return false;
    };
    let Some(previous) = order[..position]
        .iter()
        .rev()
        .find(|id| {
            outputs[**id].flags & bald_elf_types::SHF_ALLOC != 0
                && (outputs[**id].size != 0
                    || bald_layout_insert_contract::aligned_empty_cursor(script, &outputs[**id]))
        })
        .map(|id| &outputs[*id])
    else {
        return false;
    };
    bald_layout_insert_contract::carries_insert_cursor(script, previous)
}

fn text_prefix(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    output: &bald_layout_merge_types::OutputSection,
) -> bool {
    !inputs.lld
        && !inputs.injected_tails.is_empty()
        && output.name.as_ref() == b".text"
        && inputs
            .layout
            .sections
            .insert_groups()
            .any(|(insert, _)| !insert.after() && insert.anchor_bytes() == b".text")
}

/// GNU advances a load-region cursor only for addresses within that region.
fn contains_address(region: &Region, address: u64) -> bool {
    (region.origin..region.origin.saturating_add(region.length)).contains(&address)
}

/// An explicit MEMORY membership resets an overlay delta on a region change;
/// unqualified descriptions keep the preceding overlay's load offset.
pub fn load_history(
    loads: &bald_script_symbol_types::snapshots::LoadTracking,
    overlay: &bald_script_symbol_types::snapshots::Overlay,
    (vma, lma, declared): (Option<usize>, Option<usize>, Option<usize>),
    (lld, in_overlay): (bool, bool),
    permissions: bald_layout_merge_types::LoadPermissions,
) -> Option<LoadAnchor> {
    let delta = lld
        && overlay.group.is_some()
        && !overlay.interrupted
        && overlay.explicit_lma
        && !in_overlay
        && lma.is_none()
        && loads.previous.is_some_and(|(region, _)| region == declared);
    let region = if delta { loads.previous.and_then(|(vma, _)| vma) } else { vma };
    loads.last[bald_layout_script_types::region_slot(region)].filter(|_| {
        delta
            || !lld
            || loads.previous == Some((vma, lma)) && (lma.is_none() || loads.previous_permissions == Some(permissions))
    })
}
/// LLD spends the load region apart from an inherited LMA offset, but at least to the section's own end.
fn load_cursor(
    section: &bald_layout_merge_types::OutputSection,
    output: Option<&bald_script_sections::OutputSection>,
    region: &bald_script_symbol_types::snapshots::Region,
    (shared, lld): (bool, bool),
    (padding, lma): (u64, Lma),
    advances: bool,
) -> u64 {
    let start = if lld && !shared {
        let padding = if output.is_some_and(|o| o.addr.is_some()) { 0 } else { padding };
        bald_arithmetic::align_up_pow2(region.cursor.saturating_add(padding), section.align.max(1)).max(lma.get())
    } else {
        lma.get()
    };
    start.saturating_add(if advances { section.size } else { 0 })
}

/// Spend an eligible load region, for LLD independently of the section's
/// physical address unless that is `settled` (by its declared segment).
pub fn advance_load_region(
    regions: &mut [Region],
    checks: &mut RegionChecks,
    outsec: &bald_layout_merge_types::OutputSection,
    output: Option<&bald_script_sections::OutputSection>,
    (vma_region, lma_region): (Option<usize>, Option<usize>),
    (lld, allocated, settled): (bool, bool, bool),
    (padding, lma): (u64, Lma),
) {
    if let Some(index) = lma_region
        && outsec.size != 0
        // GNU's COPY and INFO drop SEC_ALLOC but keep the SEC_LOAD that
        // allocated contents give, so those take load-region room.
        && (allocated || lld || output.is_some_and(|o| o.align_with_input || o.nonalloc && outsec.allocated_script_inputs()))
        && (lld || output.is_some_and(|o| o.lma_region.is_some()) || contains_address(&regions[index], lma.get()))
        && (!outsec.is_nobits() || lld || output.is_some_and(|o| o.align_with_input))
    {
        let shared = lld && lma_region == vma_region;
        let advances = !shared && !(outsec.flags & bald_elf_types::SHF_TLS != 0 && outsec.is_nobits());
        regions[index].cursor =
            load_cursor(outsec, output, &regions[index], (settled || shared, lld), (padding, lma), advances);
        checks.check(&regions[index], index, &outsec.name);
    }
}

/// Diagnose an allocated address extent before spending MEMORY cursors. GNU
/// lets a section's last byte be the top of the address space.
pub fn validate_extent(section: &bald_layout_merge_types::OutputSection, lld: bool) -> anyhow::Result<()> {
    let (address, size) = (section.addr, section.size);
    let last = if lld { size } else { size.saturating_sub(1) };
    if !(section.flags & bald_elf_types::SHF_TLS != 0 && section.is_nobits()) && address.checked_add(last).is_none() {
        return Err(bald_error::invalid_invocation(format!(
            "linker script: cannot move location counter backwards: section `{}' at {address:#x} of size {size:#x} runs past the end of the address space",
            String::from_utf8_lossy(&section.name)
        )));
    }
    Ok(())
}

pub fn absent_region(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    regions: &[Region],
    output: &bald_script_sections::OutputSection,
) -> Result<Option<usize>> {
    if inputs.lld { Ok(None) } else { declared_in(inputs, regions, output) }
}

/// Where an otherwise removed output description starts, and whether that is
/// the default region's own counter (`default`, for a body GNU ld keeps).
pub fn absent_start(
    output: &bald_script_sections::OutputSection,
    (regions, region): (&[Region], Option<usize>),
    overlay: &Overlay,
    (dot, default): (u64, Option<u64>),
) -> (u64, bool) {
    let default = default.filter(|_| !regions.is_empty() && region.is_none() && output.addr.is_none());
    let start = if output.overlay.is_some() && output.overlay == overlay.group {
        overlay.vma
    } else if let Some(default) = default {
        default
    } else if output.overwrite_orphan && output.nonalloc {
        0
    } else {
        region.map_or(dot, |index| regions[index].cursor)
    };
    (start, default.is_some())
}

/// The explicit load cursor of an otherwise removed output description.
pub fn absent_load(
    output: &bald_script_sections::OutputSection,
    regions: &[Region],
    (at, align): (Option<u64>, u64),
    script: &bald_script_sections::Sections,
    loads: &mut bald_script_symbol_types::snapshots::LoadTracking,
    region: Option<usize>,
    in_overlay: bool,
) -> anyhow::Result<Option<u64>> {
    let (_, inherited) =
        load_region(Some(output), script, regions, loads.previous, (region, region), (true, in_overlay))?;
    if !script.lld {
        loads.previous = Some((region, inherited));
    }
    Ok(at
        .or_else(|| {
            output.lma_region.as_deref().and_then(|name| {
                regions.iter().find(|r| r.name == name).map(|r| bald_arithmetic::align_up_pow2(r.cursor, align.max(1)))
            })
        })
        .or_else(|| inherited.map(|index| bald_arithmetic::align_up_pow2(regions[index].cursor, align.max(1)))))
}

/// GNU's lang_propagate_lma_regions: a section with no AT, AT> or address
/// takes the previous one's AT> region when both declare the same `>`
/// region, no region at all included. The caller passes no declared region
/// for a default-script statement an INSERT keeps: GNU propagates none there.
pub fn load_region(
    output: Option<&bald_script_sections::OutputSection>,
    script: &bald_script_sections::Sections,
    regions: &[bald_script_symbol_types::snapshots::Region],
    previous: Option<(Option<usize>, Option<usize>)>,
    (declared, vma): (Option<usize>, Option<usize>),
    (_allocated, in_overlay): (bool, bool),
) -> anyhow::Result<(Option<usize>, Option<usize>)> {
    let load = match output.and_then(|o| o.lma_region.as_deref()) {
        Some(name) => Some(bald_layout_script_state::region_index(script, regions, name)?),
        None if !in_overlay && output.is_none_or(|o| o.at.is_none() && o.addr.is_none()) => {
            previous.filter(|&(region, _)| !script.lld && region == declared).and_then(|(_, load)| load)
        }
        None => None,
    };
    Ok((if script.lld { vma } else { declared }, load))
}
