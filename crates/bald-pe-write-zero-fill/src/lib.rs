//! The zero fill of file-backed BSS a PE link merges into code.
use anyhow::{Context, Result};
use bald_coff::CoffObject;
use bald_coff_index::SectionFamilies;
use bald_pe_write_types::OutputSectionId;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};

/// Zero file-backed BSS merged into code, preserving trap fill in gaps.
pub fn zero_code_storage(
    par: &bald_par::Par,
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    prepared: &bald_pe_write_prepare::Prepared<'_>,
) -> Result<()> {
    use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_UNINITIALIZED_DATA};
    let code = |out: OutputSectionId| {
        let section = &prepared.outsecs[out.index()];
        (section.has_raw && section.chars & IMAGE_SCN_CNT_CODE != 0).then_some((section.file_off, section.raw_size()))
    };
    // Scan the many input sections in parallel; few, if any, need a fill.
    let scanned: Vec<Result<Vec<_>>> = (par.iter(objects).zip(&prepared.placements))
        .filter(|(object, _)| object.has_sections(SectionFamilies::ZERO_BACKED))
        .map(|(object, placements)| {
            let mut ranges = Vec::new();
            for (si, placement) in placements.kept() {
                let header = &object.sections[si];
                if !placement.dropped()
                    && header.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0
                    && let Some((start, raw)) = code(placement.out)
                {
                    let raw = bald_pe_write_plan::aligned_size(raw, prepared.file_align)?;
                    let size = u64::from(header.size_of_raw_data.max(header.virtual_size));
                    ranges.push((start + placement.off.min(raw), size.min(raw.saturating_sub(placement.off))));
                }
            }
            Ok(ranges)
        })
        .collect();
    let mut ranges = Vec::new();
    for object in scanned {
        ranges.extend(object?);
    }
    let main = prepared.common_out.into_iter().flat_map(|out| prepared.common_spans.iter().map(move |&at| (out, at)));
    let elsewhere = prepared.script_commons.iter().filter_map(|c| c.elsewhere.map(|(out, off)| (out, (off, c.size))));
    for (out, (offset, size)) in main.chain(elsewhere) {
        if !prepared.outsecs[prepared.canonical(out).index()].has_raw {
            continue;
        }
        let start = prepared.outsecs[out.index()].file_off;
        let root = &prepared.outsecs[prepared.canonical(out).index()];
        let raw = bald_pe_write_plan::aligned_size(root.raw_size(), prepared.file_align)?
            .saturating_sub(start.saturating_sub(root.file_off));
        ranges.push((
            start.checked_add(offset.min(raw)).context("COMMON zero fill overflows")?,
            size.min(raw.saturating_sub(offset)),
        ));
    }
    for (offset, size) in ranges.into_iter().filter(|&(_, size)| size != 0) {
        let size = usize::try_from(size)?;
        let range = bald_pe_write_plan::output_range(file.len(), offset, size, "code zero fill")?;
        file[range].fill(0);
    }
    Ok(())
}
