//! Mandatory padding is remeasured only where SUBALIGN breaks the usual
//! input-alignment premise. Optional instruction decisions remain fixed.
use anyhow::{Result, bail};
use bald_elf_types::{R_RISCV_ALIGN, SHF_EXECINSTR};
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_placement::{Deletions, SectionDels};
use bald_layout_types::Layout;

pub fn needed(layout: &Layout<'_>) -> bool {
    layout.sections.outsecs.iter().any(|s| s.flags & SHF_EXECINSTR != 0 && s.script_input_policy.subalign().is_some())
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
    for (file, object) in files.iter().enumerate() {
        for (section, placement) in layout.sections.placements[file].iter().enumerate() {
            let Some(output) = placement.out_sec.output_section() else { continue };
            let output = &layout.sections.outsecs[output];
            if output.flags & SHF_EXECINSTR == 0 || output.script_input_policy.subalign().is_none() {
                continue;
            }
            let id = InputSectionId::from_usize_unchecked(file, section);
            let base = output.addr + placement.offset;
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
                let Some(keep) = retained(position, alignment, max_skip, available) else {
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
        }
    }
    Ok(result)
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

#[cfg(kani)]
mod proofs;
