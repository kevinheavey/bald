#![forbid(unsafe_code)]

//! The offsets of a link's contributions in their output sections.

use bald_arithmetic::align_up_pow2 as align_up;
use bald_par::ParIteratorExt as _;
use bald_pe_write_plan::OutSec;
use bald_pe_write_types::{InputSectionRef, OutputSectionId};
use rayon::prelude::*;

/// What placing one contribution needs to know of its section.
pub struct Needs {
    /// The logarithm of its alignment.
    pub align: u8,
    /// The GNU import table group (1 or 2) it begins, if any.
    pub group: u8,
    /// Whether it has file data.
    pub raw: bool,
    pub padding: u32,
    pub reserved: u64,
}

/// Give the contribution with `needs` room in `os` from `start` on.
pub fn give_room(os: &mut OutSec, start: u64, align: u64, needs: &Needs) -> u64 {
    let off = align_up(start + u64::from(needs.padding), align);
    os.has_raw |= needs.raw;
    // Early merges cap the initialized range before chunks have offsets.
    // Advance that cap for file-backed chunks; trailing BSS stays virtual.
    if let Some(initialized) = &mut os.initialized_size
        && needs.raw
    {
        *initialized = (*initialized).max(off + needs.reserved);
    }
    os.size = off + needs.reserved;
    off
}

pub fn is_by_output(par: &bald_par::Par, contributions: &[(InputSectionRef, OutputSectionId, u64)]) -> bool {
    par.windows(contributions, 2).with_min_len(1 << 14).all(|pair| pair[0].1 <= pair[1].1)
}

/// Each contribution's offset, where those of an output section are
/// together: the sections are laid out beside each other.
pub fn offsets_by_output(
    par: &bald_par::Par,
    contributions: &[(InputSectionRef, OutputSectionId, u64)],
    needs: &[Needs],
    outsecs: &mut [OutSec],
) -> Vec<u64> {
    // By every worker: one would fault its pages in for as long as the rest takes.
    let mut offsets: Vec<u64> = par.into_iter(0..needs.len()).map(|_| 0).collect();
    let mut rest = (contributions, needs, &mut offsets[..]);
    let runs: Vec<_> = (outsecs.iter_mut().enumerate())
        .map(|(index, os)| {
            let count = rest.0.partition_point(|contribution| contribution.1.index() <= index);
            rest.0 = &rest.0[count..];
            let needs = rest.1.split_off(..count).expect("as many needs as contributions");
            (os, needs, rest.2.split_off_mut(..count).expect("as many offsets as contributions"))
        })
        .collect();
    par.into_iter(runs).with_max_len(1).for_each_par(|par, (os, needs, offsets)| {
        // Early merges' caps depend on what comes before.
        if needs.len() < 2 * RUN || os.initialized_size.is_some() {
            for (needs, offset) in needs.iter().zip(offsets) {
                *offset = give_room(os, os.size, 1 << needs.align, needs);
            }
        } else {
            (os.size, os.has_raw) = lay_out(par, needs, offsets, (os.size, os.has_raw));
        }
    });
    offsets
}

/// Contributions that one worker lays out.
const RUN: usize = 1 << 14;

/// `give_room` to each of `needs`, by every worker: the end of the last, and
/// whether any has file data. From a run's first contribution with its
/// largest alignment on, how far apart its offsets are does not depend on
/// what comes before the run.
fn lay_out(par: &bald_par::Par, needs: &[Needs], offsets: &mut [u64], (mut end, raw): (u64, bool)) -> (u64, bool) {
    let next = |end: u64, needs: &Needs| align_up(end + u64::from(needs.padding), 1 << needs.align);
    // Where that one is, and how far after its offset the run ends.
    let runs: Vec<(usize, u64, bool)> = (par.chunks(needs, RUN))
        .map(|run| {
            let align = run.iter().map(|needs| needs.align).max().unwrap_or(0);
            let first = run.iter().position(|needs| needs.align == align).unwrap_or(0);
            let end = run[first + 1..].iter().fold(run[first].reserved, |end, needs| next(end, needs) + needs.reserved);
            (first, end, run.iter().any(|needs| needs.raw))
        })
        .collect();
    let mut starts = Vec::with_capacity(runs.len());
    for (run, &(first, length, _)) in needs.chunks(RUN).zip(&runs) {
        starts.push(end);
        end = run[..first].iter().fold(end, |end, needs| next(end, needs) + needs.reserved);
        end = next(end, &run[first]) + length;
    }
    par.chunks(needs, RUN).zip(par.chunks_mut(offsets, RUN)).zip(starts).for_each(|((run, offsets), mut end)| {
        for (needs, offset) in run.iter().zip(offsets) {
            *offset = next(end, needs);
            end = *offset + needs.reserved;
        }
    });
    (end, raw || runs.iter().any(|run| run.2))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runs_are_laid_out_as_one_pass_does() {
        let mut state = 1u64;
        let mut random = |below: u64| {
            state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
            (state >> 33) % below
        };
        let needs: Vec<Needs> = (0..5 * RUN + 77)
            .map(|at| Needs {
                align: if at % 9_000 == 8_999 { 12 } else { random(6) as u8 },
                group: 0,
                raw: at == 3 * RUN,
                padding: random(3) as u32 * 5,
                reserved: random(70),
            })
            .collect();
        let mut expected = Vec::new();
        let mut end = 12_345;
        for needs in &needs {
            let offset = align_up(end + u64::from(needs.padding), 1 << needs.align);
            end = offset + needs.reserved;
            expected.push(offset);
        }
        let mut offsets = vec![0; needs.len()];
        let laid_out = bald_test_support_par::par(|par| lay_out(par, &needs, &mut offsets, (12_345, false)));
        assert_eq!(laid_out, (end, true));
        assert!(offsets == expected);
    }
}
