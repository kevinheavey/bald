//! Mandatory padding is remeasured only where SUBALIGN breaks the usual
//! input-alignment premise. Optional instruction decisions remain fixed.
use anyhow::{Result, bail};
use bald_elf_types::{R_RISCV_ALIGN, SHF_EXECINSTR};
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_placement::{Deletions, SectionDels};
use bald_layout_types::Layout;

pub fn needed(layout: &Layout<'_>) -> bool {
    layout.sections.outsecs.iter().any(|s| s.flags & SHF_EXECINSTR != 0 && s.script_input_policy.subaligned())
}

/// Dependencies point forward through input placement. Bound retries by
/// section count and also cap pathological script feedback explicitly.
pub fn settle<'link>(
    files: &[FileRef<'link>],
    mut layout: Layout<'link>,
    fixed: Deletions,
    mut build: impl FnMut(Deletions) -> Result<Layout<'link>>,
) -> Result<Layout<'link>> {
    let limit = files.iter().map(|f| f.sections.len()).sum::<usize>().saturating_add(2).min(1024);
    for _ in 0..limit {
        let next = plan(files, &layout, &fixed)?;
        if next == layout.relocations.deletions {
            return Ok(layout);
        }
        drop(layout);
        layout = build(next)?;
    }
    bail!("SUBALIGN relaxation padding did not converge after {limit} layouts")
}

fn padding(rtype: u32, addend: i64, symbol: u32, offset: u64, size: u64) -> Option<(u64, u64, u64)> {
    if rtype == R_RISCV_ALIGN {
        return bald_riscv_encoding::padding_alignment(addend, offset, size).map(|a| (a, addend as u64, 0));
    }
    if symbol == 0 {
        let alignment = (addend as u64).checked_add(4)?;
        return (alignment >= 4 && alignment.is_power_of_two()).then_some((alignment, alignment - 4, 0));
    }
    let power = addend & 255;
    (2..64).contains(&power).then(|| (1u64 << power, (1u64 << power) - 4, (addend as u64) >> 8))
}

fn plan(files: &[FileRef<'_>], layout: &Layout<'_>, fixed: &Deletions) -> Result<Deletions> {
    let riscv = layout.target.arch.is_riscv();
    let kind = if riscv { R_RISCV_ALIGN } else { bald_elf_loongarch::R_LARCH_ALIGN };
    let mut result = fixed.clone();
    let present = &layout.relocations.deletions;
    // An input's new size moves the ones after it. Carry that along, or
    // each round would settle little more than one more input.
    let mut inputs = Vec::new();
    for (file, placements) in layout.sections.placements.iter().enumerate() {
        for (section, placement) in placements.iter().enumerate() {
            let Some(output) = placement.out_sec.output_section() else { continue };
            let outsec = &layout.sections.outsecs[output];
            if outsec.flags & SHF_EXECINSTR != 0 && outsec.script_input_policy.subaligned() {
                let id = InputSectionId::from_usize_unchecked(file, section);
                inputs.push((output, outsec.addr + placement.offset, id));
            }
        }
    }
    inputs.sort_unstable();
    for inputs in inputs.chunk_by(|a, b| a.0 == b.0) {
        // What SUBALIGN aligns to divides every start.
        let known = layout.sections.outsecs[inputs[0].0].script_input_policy.subalign();
        let step =
            known.unwrap_or_else(|| 1 << inputs.iter().fold(0, |all, input| all | input.1).trailing_zeros().min(63));
        let mut before = None;
        for &(_, address, id) in inputs {
            let (file, section) = (id.file().index(), id.section().index());
            let object = &files[file];
            let base = moved_start(address, before.as_ref(), step);
            let old = fixed.section(id);
            let ranges = fixed.ranges(id);
            let mut deletions = ranges.to_vec();
            let mut removed = 0;
            let mut sorted = Vec::new();
            let relocations = object.relas_for(section)?.in_offset_order(&mut sorted);
            for r in relocations.iter().filter(|r| r.rtype() == kind) {
                let off = r.r_offset;
                let (alignment, count, max_skip) =
                    padding(kind, r.r_addend, r.sym(), off, object.sections[section].sh_size)
                        .ok_or_else(|| anyhow::anyhow!("{}: invalid ALIGN padding at {off:#x}", object.name))?;
                let end = off
                    .checked_add(count)
                    .filter(|end| *end <= object.sections[section].sh_size)
                    .ok_or_else(|| anyhow::anyhow!("{}: ALIGN padding exceeds section", object.name))?;
                let start_mapped = old.map_or(off, |d| d.remap_boundary(off.into()).get());
                let end_mapped = old.map_or(end, |d| d.remap_boundary(end.into()).get());
                let available = end_mapped - start_mapped;
                let position = base + start_mapped - removed;
                // Only a start that this layout has can be refused.
                let keep = retained(position, alignment, max_skip, available)
                    .or_else(|| retained(position - base + address, alignment, max_skip, available));
                let Some(keep) = keep else {
                    bail!("{}: insufficient ALIGN padding at {off:#x}", object.name);
                };
                trim_padding(off, end, keep, ranges, &mut |range| deletions.push(range))?;
                removed += available - keep;
            }
            if deletions.len() != ranges.len() {
                deletions.sort_unstable();
                let rebases = old.map(|d| d.register_rebases().clone()).unwrap_or_default();
                let next = SectionDels::try_with_sorted(deletions, rebases)
                    .ok_or_else(|| anyhow::anyhow!("{}: overlapping ALIGN deletion ranges", object.name))?;
                result.insert(id, next);
            }
            let size = object.sections[section].sh_size;
            let end = address.wrapping_add(size - present.total(id));
            // An input folded into another has its place.
            if before.as_ref().is_none_or(|before: &Moved| before.end.0 <= end) {
                before = Some(Moved { start: (address, base), end: (end, base.wrapping_add(size - result.total(id))) });
            }
        }
    }
    Ok(result)
}

/// Where an input starts and ends in the layout measured, and in the next.
struct Moved {
    start: (u64, u64),
    end: (u64, u64),
}

/// Where the input at `address` goes once the one before it moves, under a
/// SUBALIGN of `step`. Any other gap between them is a script's, and stays.
fn moved_start(address: u64, before: Option<&Moved>, step: u64) -> u64 {
    let Some(&Moved { start, end }) = before else { return address };
    let up = |end: u64| end.wrapping_add(step - 1) & !(step - 1);
    if address == start.0 {
        start.1
    } else if address == up(end.0) {
        up(end.1)
    } else {
        up(address.wrapping_add(end.1.wrapping_sub(end.0)))
    }
}

#[inline(always)]
fn retained(position: u64, alignment: u64, max_skip: u64, available: u64) -> Option<u64> {
    let mut keep = position.wrapping_neg() & (alignment - 1);
    if max_skip != 0 && keep > max_skip {
        keep = 0;
    }
    (keep <= available).then_some(keep)
}

#[inline(always)]
fn trim_padding(
    off: u64,
    end: u64,
    mut keep: u64,
    ranges: &[(u32, u32)],
    emit: &mut impl FnMut((u32, u32)),
) -> Result<(), std::num::TryFromIntError> {
    let mut at = off;
    let first = ranges.partition_point(|&(start, size)| u64::from(start) + u64::from(size) <= off);
    for &(start, size) in &ranges[first..] {
        if u64::from(start) >= end {
            break;
        }
        erase_tail(at, u64::from(start).min(end), &mut keep, emit)?;
        at = at.max(u64::from(start) + u64::from(size));
    }
    erase_tail(at, end, &mut keep, emit)?;
    Ok(())
}
fn erase_tail(
    start: u64,
    end: u64,
    keep: &mut u64,
    emit: &mut impl FnMut((u32, u32)),
) -> Result<(), std::num::TryFromIntError> {
    if end <= start {
        return Ok(());
    }
    let saved = (*keep).min(end - start);
    *keep -= saved;
    if start + saved < end {
        emit((u32::try_from(start + saved)?, u32::try_from(end - start - saved)?));
    }
    Ok(())
}

#[test]
fn an_input_follows_the_new_end_of_the_one_before_it() {
    let before = Moved { start: (0x100, 0x104), end: (0x121, 0x11d) };
    let moved = |address, step| moved_start(address, Some(&before), step);
    assert_eq!(moved_start(0x130, None, 4), 0x130);
    // Right after it, padded to 8, folded into it, and after `. += 16`.
    assert_eq!([moved(0x121, 1), moved(0x128, 8), moved(0x100, 4)], [0x11d, 0x120, 0x104]);
    assert_eq!([moved(0x131, 1), moved(0x134, 4)], [0x12d, 0x130]);
}
