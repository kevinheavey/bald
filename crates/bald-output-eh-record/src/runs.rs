//! Threads share the records of `.eh_frame` by runs.

use crate::{FragContext, Written, WrittenRun, write_mapped};
use anyhow::Result;
use bald_eh_frame_runs::in_order;
use bald_input_cache_types::FdeOutputSlot;
use bald_layout_script_types::Frag;
use bald_output_compare::scratch::clear_gap;
use bald_par::Par;
use rayon::iter::ParallelIterator;

/// The code address and place of each FDE, in the order of the records.
pub type Rows = Vec<(u64, u64)>;

/// Write the records to `out`, their part of the section. Return the rows for the index if there is a `header`, and the
/// slots of each file if the link records them.
pub fn write_records(
    par: &Par,
    context: &FragContext<'_, '_, '_>,
    header: bool,
    preserve: bool,
    out: &mut [u8],
) -> Result<(Rows, Vec<Vec<FdeOutputSlot>>)> {
    let eh = context.layout.eh;
    let records = Written::<true> { eh, frags: &eh.frags };
    // Records normally occupy ascending, disjoint output ranges. That lets
    // fixed runs of records own disjoint slices of `.eh_frame`; anything
    // else keeps the single serial run over the whole section.
    // A fresh single-thread writer owns the whole zeroed section already.
    // Keep its relocation cursor and FDE allocation across fragment chunks.
    let partition = preserve || rayon::current_num_threads() > 1;
    let disjoint = partition && in_order(&records, eh.size);
    let compare_runs = preserve && disjoint;
    if preserve && !disjoint {
        // Irregular plans retain the original whole-region zero + serial writer.
        out.fill(0);
    }
    let big = context.layout.arch.big_endian();
    let results = par
        .into_iter(cut(&records, out, disjoint, preserve))
        .map(|Run { frags, start, bytes }| -> Result<WrittenRun> {
            let render = |bytes: &mut [u8]| match (big, compare_runs) {
                (true, true) => write_mapped::<true, true>(context, frags, start, bytes),
                (false, true) => write_mapped::<false, true>(context, frags, start, bytes),
                (true, false) => write_mapped::<true, false>(context, frags, start, bytes),
                (false, false) => write_mapped::<false, false>(context, frags, start, bytes),
            };
            if compare_runs && let Some(written) = bald_output_compare::scratch::materialize(bytes, render)? {
                return Ok(written);
            }
            render(bytes)
        })
        .collect::<Vec<_>>();
    let mut rows = Vec::with_capacity(if header { eh.fde_count } else { 0 });
    let mut file_slots = if context.recording { vec![Vec::new(); context.files.len()] } else { Vec::new() };
    for result in results {
        let WrittenRun { fdes, slots, .. } = result?;
        if header {
            rows.extend(fdes);
        }
        if context.recording {
            for (file, slot) in slots {
                file_slots[file].push(slot);
            }
        }
    }
    Ok((rows, file_slots))
}

/// Records that one thread writes to `bytes`, which begin at `start` of the records' part of the section.
struct Run<'a> {
    frags: &'a [Frag],
    start: usize,
    bytes: &'a mut [u8],
}

/// How many records a run has at least, unless it is the last one.
const RUN: usize = 4096;

/// Cut `rest`, the records' part of the section, into runs if the records are `disjoint`. With `preserve`, clear the
/// bytes between runs.
fn cut<'a>(records: &Written<'a, true>, mut rest: &'a mut [u8], disjoint: bool, preserve: bool) -> Vec<Run<'a>> {
    let mut runs = Vec::new();
    if !disjoint || records.frags.len() <= RUN {
        runs.push(Run { frags: records.frags, start: 0, bytes: rest });
        return runs;
    }
    let mut base = 0;
    let mut first = 0;
    while first < records.frags.len() {
        // Offsets are at most the size of this section, which fits.
        let run = bald_eh_frame_runs::run(records, first, RUN);
        let (start, end) = (run.start as usize, run.end as usize);
        let whole = rest;
        let (gap, tail) = whole.split_at_mut(start - base);
        if preserve {
            clear_gap(gap);
        }
        let (bytes, tail) = tail.split_at_mut(end - start);
        runs.push(Run { frags: &records.frags[first..run.last], start, bytes });
        rest = tail;
        base = end;
        first = run.last;
    }
    if preserve {
        clear_gap(rest);
    }
    runs
}
