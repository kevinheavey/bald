use super::exception_records;
use bald_coff::CoffObject;
use bald_pe_incr_model::FIXED_RUN;
use bald_pe_incr_refs::policy::fixed_position;
use bald_pe_write_prepare::Prepared;
use rayon::prelude::*;
pub fn runs(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    p: &Prepared<'_>,
    hot: &[bool],
) -> Vec<Vec<(u32, u64, u64)>> {
    // Every contribution as (output, offset, end, object, never moves),
    // sorted by place.
    let mut all: Vec<(u32, u64, u64, u32, bool)> = par
        .iter(objects)
        .zip(&p.placements)
        .enumerate()
        .flat_map_iter(|(oi, (object, placements))| {
            placements.iter().enumerate().filter_map(move |(si, placement)| {
                if placement.dropped() || placement.folded || exception_records(object.section_name_at(si)) {
                    return None;
                }
                let size = if hot[oi] {
                    bald_pe_write_plan::incremental_slot(object, si)
                } else {
                    bald_pe_write_plan::cold_slot(object, si)
                };
                (size != 0).then(|| {
                    (
                        placement.out.index() as u32,
                        placement.off,
                        placement.off + size,
                        oi as u32,
                        fixed_position(object.section_name_at(si)),
                    )
                })
            })
        })
        .collect();
    par.sort_unstable_by_key(&mut all, |c| (c.0, c.1));
    sorted_runs(&all, objects.len())
}

#[inline(always)]
fn sorted_runs(all: &[super::Run], count: usize) -> super::Runs {
    let mut runs = vec![Vec::new(); count];
    {
        let mut i = 0;
        while i < all.len() {
            let (j, oi, (out, start, len)) = next_run(all, i);
            runs[oi as usize].push((out, start, len));
            i = j;
        }
        runs
    }
}

#[inline(always)]
fn next_run(all: &[super::Run], i: usize) -> (usize, u32, (u32, u64, u64)) {
    let (out, start, mut end, oi, fixed) = all[i];
    let mut j = i + 1;
    // Alignment padding between one object's contributions is its own.
    // Sections that may never move get runs of their own.
    while j < all.len() && all[j].0 == out && all[j].3 == oi && all[j].4 == fixed && all[j].1 <= end + 64 {
        end = end.max(all[j].2);
        j += 1;
    }
    let out = out | if fixed { FIXED_RUN } else { 0 };
    (j, oi, (out, start, end - start))
}
