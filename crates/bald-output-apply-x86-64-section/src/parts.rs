//! Share the relocations of one huge debug section between workers.
use anyhow::Result;
use bald_elf_types::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_DTPOFF32, R_X86_64_DTPOFF64, R_X86_64_NONE, SHF_ALLOC,
};
use bald_input_types::ObjectFile;
use bald_output_apply_types::{Job, RelocationLayout};
use bald_resolve_types::Resolution;

use crate::{Part, WHOLE, dispatch};

/// A debug section of one huge object (a Rust fat-LTO crate's `.debug_info`:
/// 12 MB, 950k relocations) is one job, written by one worker. Its words
/// write only their own bytes, so it can be shared by offset: each share
/// starts at a relocation at least a word past the previous one, which is a
/// plain data word that consumes no neighbour. Relocations must be sorted.
pub(crate) fn split(
    job: &Job,
    len: usize,
    obj: &ObjectFile<'_>,
    layout: &RelocationLayout<'_, '_>,
) -> Option<Vec<Part>> {
    // Split only tables big enough to be a link's tail: a debug link's many
    // ordinary objects already keep every worker busy one job each.
    const MIN: usize = 1 << 17;
    let shndx = job.section.section().index();
    if layout.report_errors.is_some()
        || obj.sections[shndx].sh_flags & SHF_ALLOC != 0
        || !layout.deletions.is_empty()
        || layout.x86_jump_flips.contains_key(&job.section)
        || obj.lazy_relas.binary_search_by_key(&(shndx as u32), |table| table.target()).is_ok()
        || rayon::current_num_threads() < 2
    {
        return None;
    }
    let relas = obj.relas.get(shndx);
    let n = relas.len();
    if n < MIN || !(1..n).all(|i| relas.at(i - 1).r_offset <= relas.at(i).r_offset) {
        return None;
    }
    let word = |rtype: u32| {
        matches!(
            rtype,
            R_X86_64_NONE | R_X86_64_64 | R_X86_64_32 | R_X86_64_32S | R_X86_64_DTPOFF32 | R_X86_64_DTPOFF64
        )
    };
    let shares = (rayon::current_num_threads() * 2).min(n >> 16);
    let mut parts = vec![WHOLE];
    parts[0].end = n;
    for share in 1..shares {
        let mut at = share * n / shares;
        while at < n && !(relas.at(at).r_offset >= relas.at(at - 1).r_offset + 8 && word(relas.at(at - 1).rtype())) {
            at += 1;
        }
        let base = usize::try_from(relas.at(at.min(n - 1)).r_offset).ok()?;
        if at >= n || at <= parts.last()?.first || base > len {
            continue;
        }
        parts.last_mut()?.end = at;
        parts.push(Part { base, first: at, end: n });
    }
    (parts.len() > 1).then_some(parts)
}
#[expect(clippy::too_many_arguments, reason = "the section's parts and the Par that applies them")]
pub(crate) fn apply<'link>(
    par: &bald_par::Par,
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
    parts: &[Part],
) -> Result<bool> {
    use rayon::prelude::*;
    let mut shares = Vec::with_capacity(parts.len());
    let mut rest = &mut *dst;
    for (index, &part) in parts.iter().enumerate() {
        let next = parts.get(index + 1).map_or(part.base + rest.len(), |next| next.base);
        let (bytes, tail) = rest.split_at_mut(next - part.base);
        shares.push((part, bytes));
        rest = tail;
    }
    let found: Vec<Result<bool>> =
        par.into_iter(shares).map(|(part, bytes)| dispatch(job, bytes, obj, resolution, layout, src, part)).collect();
    let mut discarded = false;
    for result in found {
        discarded |= result?;
    }
    Ok(discarded)
}
