//! Share the relocations of a large section between workers.
#![forbid(unsafe_code)]

use anyhow::Result;
use bald_elf_types::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_DTPOFF32, R_X86_64_DTPOFF64, R_X86_64_NONE, R_X86_64_PC32,
    R_X86_64_PLT32, R_X86_64_REX_GOTPCRELX, SHF_ALLOC, SHF_EXECINSTR,
};
use bald_input_types::ObjectFile;
use bald_output_apply_types::{Job, RelocationLayout};
use bald_reloc_records::Relocations;
use rayon::prelude::*;

/// A contiguous share of one section's relocations: table indices
/// `first..end`, writing the section's bytes from `base` on.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Part {
    pub base: usize,
    pub first: usize,
    pub end: usize,
}
pub const WHOLE: Part = Part { base: 0, first: 0, end: usize::MAX };

/// PC-relative displacements are four bytes. A REX GOT load can also
/// rewrite its three leading instruction bytes during relaxation.
#[inline]
fn pc_start(row: bald_elf_abi::Rela) -> Option<u64> {
    match row.rtype() {
        R_X86_64_PC32 | R_X86_64_PLT32 => Some(row.r_offset),
        R_X86_64_REX_GOTPCRELX => row.r_offset.checked_sub(3),
        _ => None,
    }
}

/// Check every field and the boundary with the previous run before
/// handing out disjoint slices. Unknown widths or overlapping fields
/// keep the original sequential order and diagnostics.
fn code_part(relas: Relocations<'_>, len: usize, first: usize, end: usize) -> Option<Part> {
    let mut next = if first == 0 { 0 } else { relas.at(first - 1).r_offset.checked_add(4)? };
    let base = if first == 0 { 0 } else { usize::try_from(pc_start(relas.at(first))?).ok()? };
    for row in relas.slice(first..end) {
        if pc_start(row)? < next {
            return None;
        }
        next = row.r_offset.checked_add(4)?;
    }
    (next <= len as u64).then_some(Part { base, first, end })
}

/// One huge section is a single job. Share it by offset if the
/// relocations stay within the bytes each worker owns.
pub fn split(
    par: &bald_par::Par,
    job: &Job,
    len: usize,
    obj: &ObjectFile<'_>,
    layout: &RelocationLayout<'_, '_>,
) -> Option<Vec<Part>> {
    // Split only tables big enough to be a link's tail: a debug link's many
    // ordinary objects already keep every worker busy one job each.
    const MIN: usize = 1 << 17;
    let shndx = job.section.section().index();
    let relas = *obj.relas.get(shndx);
    let n = relas.len();
    let flags = obj.sections[shndx].sh_flags;
    if n < MIN
        || layout.report_errors.is_some()
        || !layout.deletions.is_empty()
        || layout.x86_jump_flips.contains_key(&job.section)
        || obj.lazy_relas.binary_search_by_key(&(shndx as u32), |table| table.target()).is_ok()
    {
        return None;
    }
    let workers = rayon::current_num_threads();
    if flags & SHF_ALLOC != 0 {
        // For smaller code sections, other output jobs hide this work.
        // Additional writers competed with the copy and the symbol table.
        const SHARES: usize = 4;
        if workers < SHARES || len < 64 << 20 || n < 2 * MIN || flags & SHF_EXECINSTR == 0 || layout.noinhibit_exec {
            return None;
        }
        pc_start(relas.at(0))?;
        let stride = n / SHARES;
        return par
            .into_iter(0..SHARES)
            .map(|part| {
                let first = stride * part;
                let end = if part + 1 == SHARES { n } else { first + stride };
                code_part(relas, len, first, end)
            })
            .collect();
    }
    // Debug sections (e.g. 950k relocations in a fat-LTO .debug_info):
    // start each share at least a word past a plain data relocation.
    if workers < 2 || !(1..n).all(|i| relas.at(i - 1).r_offset <= relas.at(i).r_offset) {
        return None;
    }
    let word = |rtype: u32| {
        matches!(
            rtype,
            R_X86_64_NONE | R_X86_64_64 | R_X86_64_32 | R_X86_64_32S | R_X86_64_DTPOFF32 | R_X86_64_DTPOFF64
        )
    };
    let shares = (workers * 2).min(n >> 16);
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

/// Give each share its own bytes, then collect errors in section order.
pub fn apply(
    par: &bald_par::Par,
    dst: &mut [u8],
    parts: &[Part],
    dispatch: impl Fn(Part, &mut [u8]) -> Result<bool> + Sync,
) -> Result<bool> {
    let mut shares = Vec::with_capacity(parts.len());
    let mut rest = &mut *dst;
    for (index, &part) in parts.iter().enumerate() {
        let next = parts.get(index + 1).map_or(part.base + rest.len(), |next| next.base);
        let (bytes, tail) = rest.split_at_mut(next - part.base);
        shares.push((part, bytes));
        rest = tail;
    }
    let found: Vec<Result<bool>> = par.into_iter(shares).map(|(part, bytes)| dispatch(part, bytes)).collect();
    let mut discarded = false;
    for result in found {
        discarded |= result?;
    }
    Ok(discarded)
}

#[test]
fn displacements_and_relaxed_instructions_must_fit_their_share() {
    let field = |r_offset, kind: u32| bald_elf_abi::Rela { r_offset, r_info: u64::from(kind), r_addend: -4 };
    let first = field(1, R_X86_64_PLT32);
    let got = field(8, R_X86_64_REX_GOTPCRELX);
    let last = field(12, R_X86_64_PC32);
    let rows = [first, got, last];
    let part = code_part(Relocations::Full(&rows), 16, 1, 3).unwrap();
    assert_eq!((part.base, part.first, part.end), (5, 1, 3));
    assert!(code_part(Relocations::Full(&rows), 15, 1, 3).is_none());
    for bad in [
        field(7, R_X86_64_REX_GOTPCRELX),
        field(4, R_X86_64_PC32),
        field(1, R_X86_64_PLT32),
        field(5, R_X86_64_64),
        field(u64::MAX, R_X86_64_PC32),
    ] {
        let rows = [first, bad];
        assert!(code_part(Relocations::Full(&rows), 16, 1, 2).is_none());
        assert!(code_part(Relocations::Full(&rows), 16, 0, 2).is_none());
    }
    assert!(pc_start(field(2, R_X86_64_REX_GOTPCRELX)).is_none());
}
