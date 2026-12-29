//! Addresses of the live data segments, one output segment after another.
use crate::AlignmentPower;
use anyhow::{Context, Result};
use bald_ragged_table::RaggedTable;
use bald_relink_reuse::Session;
use bald_wasm_object::object::Object;
use bald_wasm_strings::strings::Strings;

pub(super) struct Placed {
    pub(super) addresses: RaggedTable<Option<u64>>,
    pub(super) end: u64,
    /// The start, end and alignment exponent of the thread-local segment.
    pub(super) tls: Option<(u64, u64, u32)>,
}

/// Place `data`, whose output segments begin at `starts`, from address `from`.
pub(super) fn segments(
    objects: &[Object<'_>],
    data: &[(usize, usize)],
    starts: &[usize],
    strings: &mut Strings,
    plan: Option<&Session>,
    from: u64,
) -> Result<Placed> {
    let mut addresses = RaggedTable::filled(objects.iter().map(|object| object.data.len()), None);
    let mut end = from;
    let mut tls = None;
    for bounds in starts.windows(2) {
        let segment = &data[bounds[0]..bounds[1]];
        // Each output segment starts at its largest alignment.
        let alignment = segment.iter().map(|&(oi, di)| objects[oi].data[di].alignment()).max().unwrap_or(0);
        let start = AlignmentPower(alignment).align(end)?;
        // Ordinary segments depend on lengths and alignments, so body edits
        // preserve their address plan. String pools retain their content proof.
        let ordinary =
            segment.iter().all(|&(oi, di)| !objects[oi].data_strings[di] || strings.pool((oi, di)).is_none());
        end = if ordinary {
            run(objects, segment, plan, start, &mut addresses)?
        } else {
            pooled(objects, segment, strings, start, &mut addresses)?
        };
        if segment.first().is_some_and(|&(oi, di)| objects[oi].data[di].tls) {
            tls = Some((start, end, alignment));
        }
    }
    Ok(Placed { addresses, end, tls })
}

/// Place an output segment without merged strings.
fn run(
    objects: &[Object<'_>],
    segment: &[(usize, usize)],
    plan: Option<&Session>,
    from: u64,
    addresses: &mut RaggedTable<Option<u64>>,
) -> Result<u64> {
    let shape: Vec<_> = segment
        .iter()
        .map(|&(oi, di)| {
            let d = &objects[oi].data[di];
            (AlignmentPower(d.alignment()).bytes().0, d.bytes.len() as u64)
        })
        .collect();
    let (end, placed) = bald_layout_sequence::place(plan, b"wasm-data", from, &shape)?;
    for (&(oi, di), address) in segment.iter().zip(placed) {
        addresses[oi][di] = Some(address);
    }
    Ok(end)
}

/// Place an output segment with merged strings. The first member of a pool places all of it.
fn pooled(
    objects: &[Object<'_>],
    segment: &[(usize, usize)],
    strings: &mut Strings,
    from: u64,
    addresses: &mut RaggedTable<Option<u64>>,
) -> Result<u64> {
    let mut end = from;
    for &(oi, di) in segment {
        let d = &objects[oi].data[di];
        // Native string pools only admit segments carrying the string flag.
        // Other data needs no sparse-index lookup here or during relocation.
        if objects[oi].data_strings[di]
            && let Some(placed) = strings.place((oi, di), end)?
        {
            end = placed.end;
            addresses[oi][di] = Some(placed.address);
            continue;
        }
        end = AlignmentPower(d.alignment()).align(end)?;
        addresses[oi][di] = Some(end);
        end = end.checked_add(d.bytes.len().try_into()?).context("linear memory overflow")?;
    }
    Ok(end)
}
