use anyhow::Result;
use bald_eh_frame_hdr::Far;
use bald_eh_frame_runs::in_order;
use bald_error::implementation::{integer_context as integer, message, missing};
use bald_input_cache_state as cache;
use bald_input_cache_types::FdeOutputSlot;
use bald_input_types::FileRef;
use bald_layout_script_types::{Frag, FragKind};
use bald_output_compare::scratch::clear_gap;
use bald_output_eh_record::{EhLayout, FragContext, FrameSections, Written, WrittenRun, replay, write_mapped};
use bald_par::Par;
use bald_parallel_write::image::ImageMut;
use rayon::prelude::*;
/// A `row` for each FDE's location and size, in record order. The sizes,
/// which only GNU validates for overlap, are zero for lld. Reuses the actual
/// record relocator, for address-dependent header planning. The scratch
/// allocation is bounded by the largest FDE, never the image.
#[cold]
pub fn fde_rows<'link, T: Send>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    layout: EhLayout<'_, 'link>,
    row: impl Fn(u64, u64) -> T + Sync,
) -> Result<Vec<T>> {
    let Some(FrameSections { frame: section, .. }) = layout.sections else {
        return Ok(Vec::new());
    };
    let osec = &layout.outsecs[section];
    let context = FragContext { files, layout: &layout, osec, recording: false };
    // Replay renders each FDE alone in scratch, so runs of records are
    // independent; their results concatenate in record order.
    const RUN: usize = 4096;
    let runs: Vec<&[Frag]> = if rayon::current_num_threads() > 1 && layout.eh.frags.len() > RUN {
        layout.eh.frags.chunks(RUN).collect()
    } else {
        vec![&layout.eh.frags[..]]
    };
    let written = {
        par.into_iter(runs)
            .map(|frags| -> Result<Vec<T>> {
                let largest = (frags.iter())
                    .filter(|frag| matches!(frag.kind, FragKind::Fde { .. }))
                    .map(|frag| layout.eh.output_len(frag) as usize)
                    .max()
                    .unwrap_or(0);
                let mut scratch = vec![0; largest];
                let run = if layout.arch.big_endian() {
                    replay::<true>(&context, frags, &mut scratch)
                } else {
                    replay::<false>(&context, frags, &mut scratch)
                }?;
                let sizes = run.ranges.into_iter().chain(std::iter::repeat(0));
                Ok(run.fdes.into_iter().zip(sizes).map(|((pc, _), size)| row(pc, size)).collect())
            })
            .collect::<Result<Vec<_>>>()
    }?;
    let mut rows = bald_parallel_write::par_flatten(par, written);
    let mut current = layout.eh.generated.as_deref();
    while let Some(plan) = current {
        rows.push(row(layout.outsecs[plan.section].addr.wrapping_add(plan.code_offset), plan.span));
        current = plan.next.as_deref();
    }
    Ok(rows)
}
pub fn write_eh_frame<'link>(
    par: &Par,
    cache_session: cache::CacheRecorder<'_>,
    preserve: bool,
    out: &mut ImageMut<'_>,
    files: &[FileRef<'link>],
    layout: EhLayout<'_, 'link>,
) -> Result<()> {
    let Some(FrameSections { frame: eh_sec, header: eh_hdr_sec }) = layout.sections else {
        return Ok(());
    };
    let osec = &layout.outsecs[eh_sec];
    // Without records there can still be an empty search table to write.
    if osec.is_nobits() || osec.size == 0 && eh_hdr_sec.is_none() {
        return Ok(());
    }
    if layout.eh.base.saturating_add(layout.eh.size) > osec.size {
        return Err(message(format!(
            ".eh_frame plan requires {:#x} bytes at {:#x}, but its output section has {:#x}",
            layout.eh.size, layout.eh.base, osec.size
        )));
    }
    // The records' bytes only: a script can put input sections ahead of
    // them, which the content writer fills at the same time.
    let eh_start =
        usize::try_from(osec.offset + layout.eh.base).map_err(|e| integer(e, ".eh_frame offset exceeds usize"))?;
    let eh_size = usize::try_from(layout.eh.size).map_err(|e| integer(e, ".eh_frame size exceeds usize"))?;
    let eh_end = eh_start.checked_add(eh_size).ok_or_else(|| missing(".eh_frame output range overflows usize"))?;
    out.get(eh_start..eh_end).ok_or_else(|| missing(".eh_frame output range exceeds the image"))?;
    (osec.addr + layout.eh.base)
        .checked_add(layout.eh.size)
        .ok_or_else(|| missing(".eh_frame address range overflows u64"))?;
    // Incremental recording retains each FDE's file slot for later body updates.
    let recording = cache::incremental_enabled(cache_session.read());
    let frags = &layout.eh.frags;
    let eh_out = &mut out[eh_start..eh_end];
    // Records normally occupy ascending, disjoint output ranges. That lets
    // fixed runs of records own disjoint slices of `.eh_frame`; anything
    // else keeps the single serial run over the whole section.
    // A fresh single-thread writer owns the whole zeroed section already.
    // Keep its relocation cursor and FDE allocation across fragment chunks.
    let partition = preserve || rayon::current_num_threads() > 1;
    let records = Written::<true> { eh: layout.eh, frags };
    let disjoint = partition && in_order(&records, layout.eh.size);
    let compare_runs = preserve && disjoint;
    if preserve && !disjoint {
        // Irregular plans retain the original whole-region zero + serial writer.
        eh_out.fill(0);
    }
    const RUN: usize = 4096;
    let mut runs: Vec<(&[Frag], usize, &mut [u8])> = Vec::new();
    if disjoint && frags.len() > RUN {
        let mut rest = eh_out;
        let mut base = 0usize;
        let mut first = 0;
        while first < frags.len() {
            // Offsets are at most the size of this section, which fits.
            let run = bald_eh_frame_runs::run(&records, first, RUN);
            let (start, end) = (run.start as usize, run.end as usize);
            let (gap, tail) = std::mem::take(&mut rest).split_at_mut(start - base);
            if preserve {
                clear_gap(gap);
            }
            let (bytes, tail) = tail.split_at_mut(end - start);
            runs.push((&frags[first..run.last], start, bytes));
            rest = tail;
            base = end;
            first = run.last;
        }
        if preserve {
            clear_gap(rest);
        }
    } else {
        runs.push((frags, 0, eh_out));
    }
    let context = FragContext { files, layout: &layout, osec, recording };
    let results = par
        .into_iter(runs)
        .map(|(chunk, base, run)| -> Result<WrittenRun> {
            let render = |bytes: &mut [u8]| match (layout.arch.big_endian(), compare_runs) {
                (true, true) => write_mapped::<true, true>(&context, chunk, base, bytes),
                (false, true) => write_mapped::<false, true>(&context, chunk, base, bytes),
                (true, false) => write_mapped::<true, false>(&context, chunk, base, bytes),
                (false, false) => write_mapped::<false, false>(&context, chunk, base, bytes),
            };
            if compare_runs && let Some(written) = bald_output_compare::scratch::materialize(run, render)? {
                return Ok(written);
            }
            render(run)
        })
        .collect::<Vec<_>>();
    let header = eh_hdr_sec.is_some();
    let mut fde_table = Vec::with_capacity(if header { layout.eh.fde_count } else { 0 });
    let mut fde_slots: Vec<Vec<FdeOutputSlot>> = if recording { vec![Vec::new(); files.len()] } else { Vec::new() };
    for result in results {
        let written = result?;
        if header {
            fde_table.extend(written.fdes);
        }
        for (file, slot) in written.slots {
            fde_slots[file].push(slot);
        }
    }
    if recording {
        for (i, slots) in fde_slots.into_iter().enumerate() {
            if !slots.is_empty() {
                cache::record_fde_slots(cache_session, files[i].cache_record, slots);
            }
        }
    }
    bald_plt_unwind::write(out, layout.eh, osec, layout.outsecs, &mut fde_table)?;
    // Header v1: frame pointer, count, PC/FDE pairs; wide pointers use sdata8.
    let Some(hdr_sec) = eh_hdr_sec else {
        return Ok(());
    };
    let hdr = &layout.outsecs[hdr_sec];
    if hdr.is_nobits() {
        return Ok(());
    }
    let format = if layout.eh.wide_hdr { HeaderFormat::Wide } else { HeaderFormat::Narrow };
    bald_bucket_sort::sort_by_position(par, &mut fde_table, |&(pc, _)| pc);
    if layout.eh.table == bald_eh_frame_policy::Table::Unique {
        fde_table.dedup_by_key(|entry| entry.0);
    }
    if matches!(layout.eh.table, bald_eh_frame_policy::Table::Omit | bald_eh_frame_policy::Table::Empty) {
        let width = format as usize;
        let start = usize::try_from(hdr.offset).map_err(|e| integer(e, ".eh_frame_hdr offset exceeds usize"))?;
        if layout.eh.table == bald_eh_frame_policy::Table::Empty {
            out[start + 4 + width..start + 8 + width].fill(0);
        }
        let bytes = &mut out[start..start + 4 + width];
        bytes[..4].copy_from_slice(&[1, if width == 8 { 0x1c } else { 0x1b }, 0xff, 0xff]);
        let pointer = (osec.addr + layout.eh.base).wrapping_sub(hdr.addr + 4);
        let pointer = if layout.arch.big_endian() { pointer.to_be_bytes() } else { pointer.to_le_bytes() };
        bytes[4..].copy_from_slice(if layout.arch.big_endian() { &pointer[8 - width..] } else { &pointer[..width] });
        return Ok(());
    }
    let h = usize::try_from(hdr.offset).map_err(|e| integer(e, ".eh_frame_hdr offset exceeds usize"))?;
    let header_end = clear_header_tail(out, h, fde_table.len(), layout.eh.fde_count, format)?;
    let header = out.get_mut(h..header_end).ok_or_else(|| missing(".eh_frame_hdr output range exceeds the image"))?;
    let eh_addr = osec.addr + layout.eh.base;
    let eh_pointer = eh_addr.wrapping_sub(hdr.addr.wrapping_add(4));
    let fde_count =
        u32::try_from(fde_table.len()).map_err(|e| integer(e, ".eh_frame_hdr contains more than u32::MAX FDEs"))?;
    let big = layout.arch.big_endian();
    if matches!(format, HeaderFormat::Wide) {
        header[0] = 1;
        header[1] = 0x1c; // DW_EH_PE_pcrel | sdata8
        header[2] = 0x03; // DW_EH_PE_udata4
        header[3] = 0x3c; // DW_EH_PE_datarel | sdata8
        let put = |bytes: &mut [u8], at: usize, value: u64| {
            let value = if big { value.to_be_bytes() } else { value.to_le_bytes() };
            bytes[at..at + 8].copy_from_slice(&value);
        };
        put(header, 4, eh_pointer);
        let count = if big { fde_count.to_be_bytes() } else { fde_count.to_le_bytes() };
        header[12..16].copy_from_slice(&count);
        for (entry, (pc, fde)) in header[16..].as_chunks_mut::<16>().0.iter_mut().zip(&fde_table) {
            put(entry, 0, pc.wrapping_sub(hdr.addr));
            put(entry, 8, fde.wrapping_sub(hdr.addr));
        }
        return Ok(());
    }
    let write = match (!layout.lld && layout.arch.is_32bit(), big) {
        (false, false) => bald_eh_frame_hdr::write::<false, false>,
        (false, true) => bald_eh_frame_hdr::write::<false, true>,
        (true, false) => bald_eh_frame_hdr::write::<true, false>,
        (true, true) => bald_eh_frame_hdr::write::<true, true>,
    };
    write(par, header, hdr.addr, eh_addr, &fde_table, fde_count).map_err(|far| match far {
        Far::Frames => missing(".eh_frame pointer is out of .eh_frame_hdr's signed 32-bit range"),
        // An FDE's own encoding gives its address: an object's.
        Far::Code(pc) => bald_error::message(
            bald_error_core::ErrorKind::InvalidInput,
            format!("an FDE's address {pc:#x} is too far from .eh_frame_hdr for its table"),
        )
        .into_anyhow(),
        Far::Record => missing("FDE record is out of .eh_frame_hdr's signed 32-bit range"),
    })
}

#[derive(Clone, Copy)]
enum HeaderFormat {
    Narrow = 4,
    Wide = 8,
}

// Only unused synthetic rows belong to this writer. Input sections and
// script data can occupy the rest of the output .eh_frame_hdr section.
fn clear_header_tail(
    out: &mut ImageMut<'_>,
    start: usize,
    rows: usize,
    reserved: usize,
    format: HeaderFormat,
) -> Result<usize> {
    let end = start
        .checked_add(eh_header_size(rows, format)?)
        .ok_or_else(|| missing(".eh_frame_hdr output range overflows usize"))?;
    let reserved_end = start
        .checked_add(eh_header_size(reserved, format)?)
        .ok_or_else(|| missing(".eh_frame_hdr output range overflows usize"))?;
    out.get_mut(end..reserved_end)
        .ok_or_else(|| missing(".eh_frame_hdr reserved rows exceed the image or plan"))?
        .fill(0);
    Ok(end)
}

fn eh_header_size(rows: usize, format: HeaderFormat) -> Result<usize> {
    let width = format as usize;
    rows.checked_mul(2 * width)
        .and_then(|size| size.checked_add(8 + width))
        .ok_or_else(|| missing(".eh_frame_hdr size overflows usize"))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unused_header_rows_clear_without_touching_input_payload() {
        for format in [HeaderFormat::Narrow, HeaderFormat::Wide] {
            let width = format as usize;
            let start = 16;
            let written = 8 + width + 2 * width;
            let reserved = 8 + width + 3 * 2 * width;
            let mut output = vec![0x5a; start + reserved + 64];
            let end = clear_header_tail(&mut ImageMut::new(&mut output), start, 1, 3, format).unwrap();
            assert_eq!(end, start + written);
            assert!(output[..end].iter().all(|&byte| byte == 0x5a));
            assert!(output[end..start + reserved].iter().all(|&byte| byte == 0));
            assert!(output[start + reserved..].iter().all(|&byte| byte == 0x5a));
        }
    }

    #[test]
    fn invalid_header_reservations_leave_the_output_untouched() {
        let mut output = [0x5a; 64];
        assert!(clear_header_tail(&mut ImageMut::new(&mut output), 0, 3, 1, HeaderFormat::Narrow).is_err());
        assert!(clear_header_tail(&mut ImageMut::new(&mut output), usize::MAX, 0, 0, HeaderFormat::Narrow).is_err());
        assert!(clear_header_tail(&mut ImageMut::new(&mut output), 0, 0, usize::MAX, HeaderFormat::Wide).is_err());
        assert_eq!(output, [0x5a; 64]);
    }
}
