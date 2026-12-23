//! Edits of the x86 frame data, the New FPO stream debuggers unwind with:
//! 32-byte records sorted by the address of the code they describe.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{u16_at, u32_at};
use bald_pdb_model::Module;
use rustc_hash::FxHashMap;
use std::ops::Range;

/// A stream that the optional debug header ending the DBI stream names.
fn debug_stream(dbi: &[u8], entry: usize) -> Result<Option<usize>> {
    let header = dbi.len().checked_sub(22).context("truncated DBI debug header")?;
    let index = u16_at(dbi, header + entry * 2)?;
    Ok((index != u16::MAX).then_some(usize::from(index)))
}

/// The frame data stream with the records of the code of `modules` (their
/// DBI indices, and what they now hold), which stays where it is, replaced
/// by their new ones. `dbi` still holds the old contributions.
/// None if nothing changes.
pub fn replace(
    dbi: &[u8],
    modules: &[(usize, &Module<'_>)],
    names: &FxHashMap<&str, u32>,
    stream: impl Fn(usize) -> Result<Vec<u8>>,
) -> Result<Option<(usize, Vec<u8>)>> {
    ensure!(modules.iter().all(|(_, module)| module.old_fpo.is_empty()), "a patch does not update .debug$F records");
    let frames: Vec<_> = modules.iter().flat_map(|(_, module)| &module.frame_data).collect();
    let Some(index) = debug_stream(dbi, 9)? else {
        ensure!(frames.is_empty(), "the PDB has no stream for x86 frame data");
        return Ok(None);
    };
    let old = stream(index)?;
    let (records, tail) = old.as_chunks::<32>();
    ensure!(tail.is_empty(), "partial x86 frame data");
    let headers = stream(debug_stream(dbi, 5)?.context("the PDB has no section headers")?)?;
    let start = 64 + u32_at(dbi, 24)? as usize + 4;
    let end = start - 4 + u32_at(dbi, 28)? as usize;
    let mut code: Vec<Range<u32>> = Vec::new();
    for at in (start..end).step_by(28) {
        let module = usize::from(u16_at(dbi, at + 16)?);
        if u32_at(dbi, at + 8)? == 0 || !modules.iter().any(|(index, _)| *index == module) {
            continue;
        }
        let section = usize::from(u16_at(dbi, at)?).checked_sub(1).context("a contribution has no section")?;
        let first = u32_at(&headers, section * 40 + 12)?.checked_add(u32_at(dbi, at + 4)?);
        let first = first.context("a contribution is past 4 GiB")?;
        code.push(first..first.checked_add(u32_at(dbi, at + 8)?).context("a contribution is past 4 GiB")?);
    }
    let address = |record: &[u8; 32]| Le::get_at::<u32>(record, 0);
    let patched = |record: &[u8; 32]| code.iter().any(|range| range.contains(&address(record)));
    let (stale, mut new): (Vec<[u8; 32]>, Vec<_>) = records.iter().copied().partition(patched);
    // The frame data of a weak function that another object overrides names the
    // other's code, and cannot be told from that object's own.
    ensure!(
        stale.is_sorted_by(|a, b| address(a) < address(b)) && frames.iter().all(|(record, _)| patched(record)),
        "an overridden function's frame data describe another's code"
    );
    for (record, program) in frames {
        let mut record = *record;
        Le::put_at::<u32>(&mut record, 20, *names.get(program.as_str()).context("FPO program not in /names")?);
        new.push(record);
    }
    new.sort_by_key(address);
    ensure!(!new.is_empty() || old.is_empty(), "the PDB would lose its x86 frame data");
    let new = new.concat();
    Ok((new != old).then_some((index, new)))
}
