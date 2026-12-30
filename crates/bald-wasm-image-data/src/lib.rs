//! The data segments of an image, before they are written.
mod pending;

use anyhow::{Context as _, Result};
use bald_wasm_compress::compress::locations::Locations;
use bald_wasm_patch::{FunctionOffsets, Patcher};
use bald_wasm_segments::segments::{Names, Output};
use bald_wasm_strings::strings::Strings;
use pending::Pending;
use std::borrow::Cow;

pub struct Input<'a, 'b, 'p> {
    pub patcher: &'p Patcher<'p, 'b>,
    pub strings: &'a Strings,
    /// The kept segments of the inputs, in the order of layout.
    pub data: &'p [(usize, usize)],
    pub names: &'p Names,
    pub code_offsets: &'p Locations,
    /// How many common symbols there are.
    pub commons: usize,
    /// Whether zeros in `.bss` stay out of the module.
    pub zero_fill: bool,
}

/// Join all data to output segments: patched inputs, common symbols, which are
/// given by address and size, and pools of strings. Also returns the fields that
/// depend on the place of a function in the code section.
pub fn join<'a>(
    input: &Input<'a, 'a, '_>,
    commons: impl Iterator<Item = (u64, u64)>,
) -> Result<(Vec<Output<'a>>, FunctionOffsets)> {
    let pools = input.strings.pools();
    // Ordinary data acquired addresses monotonically in layout order. Pooled
    // strings and common symbols are appended separately and still need sorting.
    let pending = Pending::new(pools.is_empty() && input.commons == 0);
    let (mut pending, offsets) = patched(input, pending)?;
    for (address, size) in commons {
        pending.push((".bss", address, Cow::Owned(vec![0; usize::try_from(size)?]), false, input.zero_fill));
    }
    for pool in pools {
        pending.push((pool.name.as_str(), pool.base.unwrap(), Cow::Borrowed(pool.bytes.as_slice()), false, false));
    }
    Ok((pending.finish()?, offsets))
}

/// Number the segments that the module stores, from `next` on, and return the number after them. With `only_tls`, others keep theirs.
pub fn number(segments: &mut [Output<'_>], mut next: u32, only_tls: bool) -> u32 {
    for segment in segments {
        let segment = &mut segment.runtime;
        if segment.index.is_some() && (segment.tls || !only_tls) {
            segment.index = Some(next);
            next += 1;
        }
    }
    next
}

/// Add the segments of the inputs, without those that are in pools.
fn patched<'a>(input: &Input<'a, 'a, '_>, mut pending: Pending<'a>) -> Result<(Pending<'a>, FunctionOffsets)> {
    let mut offsets = FunctionOffsets::new();
    let objects = input.patcher.inputs.objects();
    for &(oi, di) in input.data {
        // Pooled strings are emitted once per pool.
        let pooled = objects[oi].data_strings[di] && input.strings.pool((oi, di)).is_some();
        if pooled {
            continue;
        }
        let address = input.patcher.data_addrs[oi][di].context("missing data address")?;
        let data = &objects[oi].data[di];
        let name = input.names.get(objects, (oi, di));
        let before = offsets.len();
        let bytes = if data.relocs.is_empty() {
            Cow::Borrowed(data.bytes)
        } else {
            Cow::Owned(input.patcher.patch_data(oi, di, input.code_offsets, &mut offsets)?)
        };
        // A function-relative initializer may become nonzero once the synthetic
        // CODE prefix is added; retain its storage until then.
        let omit = name.starts_with(".bss") && input.zero_fill && offsets.len() == before;
        pending.push((name, address, bytes, data.tls, omit));
    }
    Ok((pending, offsets))
}
