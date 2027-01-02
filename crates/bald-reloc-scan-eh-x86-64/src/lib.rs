//! x86-64 unwind demands, including GOT references to local symbols.
use anyhow::Result;
use bald_eh_field::EhField;
use bald_elf_abi::Rela;
use bald_elf_types::{
    R_X86_64_16, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_GOTPCREL, R_X86_64_PC16, R_X86_64_PC32,
    R_X86_64_PC64, R_X86_64_PLT32,
};
use bald_elf_x86_64::rtype_name;
use bald_error::implementation::message;
use bald_reloc_records::Relocations;
use bald_reloc_scan::{GF_BASE_REL, GF_DYNAMIC, GF_INTERPOSABLE, GF_UNDEFINED_WEAK};
use bald_reloc_scan_eh::EhSection;
use bald_reloc_scan_loop::demands::Demands;
use bald_reloc_scan_loop::{FileCx, Site};

/// The records that the writer drops, once a relocation asks for them.
struct Dead {
    /// Whether GNU mode drops all of them.
    all: Option<bool>,
    /// LLD mode's, in order.
    ranges: Option<Vec<std::ops::Range<u64>>>,
}

// Preserve the batched local-symbol fast path. A GOT relocation, unlike a
// direct FDE pointer, requires a slot even when its target is a local symbol.
#[inline(never)]
pub fn scan(
    cx: &FileCx<'_>,
    shndx: usize,
    out: &mut Demands,
    placements: bald_layout_placement::ScanTargets<'_>,
) -> Result<()> {
    let mut section = EhSection::new(shndx);
    let mut dead = Dead { all: None, ranges: None };
    batches(cx, shndx, &cx.obj.relas_for(shndx)?, placements, &mut section, &mut dead, out)
}

#[inline(always)]
fn batches(
    cx: &FileCx<'_>,
    shndx: usize,
    relas: &Relocations<'_>,
    placements: bald_layout_placement::ScanTargets<'_>,
    section: &mut EhSection,
    dead: &mut Dead,
    out: &mut Demands,
) -> Result<()> {
    let len = relas.len();
    for number in 0..len.div_ceil(16) {
        let first = number * 16;
        let end = (first + 16).min(len);
        if batch_asks(cx, relas, first, end) {
            batch(cx, shndx, relas, (first, end), placements, section, dead, out)?;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn batch(
    cx: &FileCx<'_>,
    shndx: usize,
    relas: &Relocations<'_>,
    (mut index, end): (usize, usize),
    placements: bald_layout_placement::ScanTargets<'_>,
    section: &mut EhSection,
    dead: &mut Dead,
    out: &mut Demands,
) -> Result<()> {
    while index < end {
        relocation(cx, shndx, relas, index, placements, section, dead, out)?;
        index += 1;
    }
    Ok(())
}

/// Whether one of these relocations names a global or can need a slot.
#[inline(always)]
fn batch_asks(cx: &FileCx<'_>, relas: &Relocations<'_>, first: usize, end: usize) -> bool {
    let (largest, got) = relas.slice(first..end).iter().fold((0u32, false), |(largest, got), rela| {
        (
            largest.max(rela.sym()),
            got | (rela.rtype() == R_X86_64_GOTPCREL || cx.common.pic && !cx.common.lld && rela.rtype() == R_X86_64_64),
        )
    });
    largest >= cx.obj.first_global as u32 || got
}

/// Whether LLD mode's writer drops the record of this relocation, if that matters.
fn dropped(cx: &FileCx<'_>, shndx: usize, relas: &Relocations<'_>, index: usize, rela: &Rela, dead: &mut Dead) -> bool {
    // These PC fields cannot fail validation or request imports. The writer
    // still prunes dead records, so they need no record-liveness lookup.
    if matches!(field(rela.rtype()), EhField::PcRelative) {
        let site = Site { cx, shndx, relas, index, rela, alloc: true };
        if site.flags() & (GF_BASE_REL | GF_DYNAMIC | GF_INTERPOSABLE | GF_UNDEFINED_WEAK) == GF_BASE_REL {
            return true;
        }
    }
    // Potential diagnostics or GOT demands need the writer's exact liveness.
    let ranges = dead.ranges.get_or_insert_with(|| {
        bald_eh_frame_live::dead_fde_ranges(cx.obj, shndx, relas, |symbol| {
            cx.common.eh.is_some_and(|eh| eh.dead_target(cx.common.resolution, cx.file, symbol as u32, true))
        })
    });
    let offset = rela.r_offset;
    let at = ranges.partition_point(|range| range.end <= offset);
    ranges.get(at).is_some_and(|range| range.contains(&offset))
}

/// Whether GNU mode's writer drops the whole section.
fn all_dropped(
    cx: &FileCx<'_>,
    shndx: usize,
    relas: &Relocations<'_>,
    placements: bald_layout_placement::ScanTargets<'_>,
) -> bool {
    if cx.common.eh.is_none()
        && !placements.indices().any(|i| placements.get(i) == Some(bald_layout_placement::DROPPED))
    {
        return false;
    }
    let ranges = bald_eh_frame_live::dead_ranges(cx.obj, shndx, relas, |symbol| {
        if let Some(eh) = cx.common.eh {
            return eh.dead_target(cx.common.resolution, cx.file, symbol as u32, cx.common.lld);
        }
        // Without link-wide context only a local target can be proven dead.
        symbol < cx.obj.first_global
            && cx
                .obj
                .sym_real_section(symbol)
                .and_then(|section| placements.get(section.index()))
                .is_some_and(|placement| placement == bald_layout_placement::DROPPED)
    });
    cx.obj.section_bytes(shndx).is_ok_and(|bytes| bald_eh_frame_live::all_records_dead(bytes, &ranges))
}

/// One relocation of a batch that may need something.
#[allow(clippy::too_many_arguments)]
fn relocation(
    cx: &FileCx<'_>,
    shndx: usize,
    relas: &Relocations<'_>,
    index: usize,
    placements: bald_layout_placement::ScanTargets<'_>,
    section: &mut EhSection,
    dead: &mut Dead,
    out: &mut Demands,
) -> Result<()> {
    let first_global = cx.obj.first_global as u32;
    let rela = relas.at(index);
    let got = rela.rtype() == R_X86_64_GOTPCREL;
    if cx.common.lld && (rela.sym() >= first_global || got) && dropped(cx, shndx, relas, index, &rela, dead) {
        return Ok(());
    }
    if got {
        if !cx.common.lld {
            let all = match dead.all {
                Some(all) => all,
                None => all_dropped(cx, shndx, relas, placements),
            };
            dead.all = Some(all);
            if all {
                return Ok(());
            }
        }
        if rela.sym() as usize >= cx.obj.symbols.len() {
            return Err(message(format!(
                "{}: .eh_frame relocation references bad symbol index {}",
                cx.obj.name,
                rela.sym()
            )));
        }
        out.got_address(&Site { cx, shndx, relas, index, rela: &rela, alloc: true });
    } else if rela.sym() >= first_global || cx.common.pic && !cx.common.lld && rela.rtype() == R_X86_64_64 {
        section.relocation(cx, relas, index, field(rela.rtype()), rtype_name, out)?;
    }
    Ok(())
}

fn field(kind: u32) -> EhField {
    match kind {
        R_X86_64_64 | R_X86_64_32 | R_X86_64_32S | R_X86_64_16 => EhField::Absolute,
        R_X86_64_PC16 | R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_PC64 => EhField::PcRelative,
        _ => EhField::Other,
    }
}
