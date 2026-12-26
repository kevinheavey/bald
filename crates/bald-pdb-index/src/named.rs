//! The named records of the global record stream, and the places of retired
//! ones.
use crate::index::{name, named_record_size, record_name};
use crate::records::Records;
use crate::types::{numeric_end, u16_at};
use anyhow::{Context, Result};
use bald_binary_read::endian::{ByteOrder, Le};
use rustc_hash::{FxHashMap, FxHashSet};
use std::ops::Range;

/// The name of a record in the global record stream, for its hash entry.
pub fn global_name(record: &[u8]) -> Result<&[u8]> {
    name(record, name_start(record)?)
}

/// Where a global record's name starts.
pub fn name_start(record: &[u8]) -> Result<usize> {
    match u16_at(record, 2)? {
        0x1125 | 0x1127 | 0x110c | 0x110d | 0x1112 | 0x1113 | 0x110e => Ok(14),
        0x1108 => Ok(8),
        0x1107 => numeric_end(record, 8),
        kind => anyhow::bail!("unexpected global CodeView record {kind:#x}"),
    }
}

/// The record at `offset`.
pub fn record_at(global: &[u8], offset: u32) -> Result<&[u8]> {
    Records::from(global).at(offset)
}

/// Records that left a hash, by name and size: new ones take their places,
/// so that an object patched again and again does not append all its names
/// each time.
pub struct Vacated<'a>(FxHashMap<(&'a [u8], usize), Vec<u32>>);

impl<'a> Vacated<'a> {
    pub fn new(global: &[u8], removed: &[u32], names: impl Iterator<Item = &'a [u8]>) -> Self {
        let mut places: FxHashMap<_, Vec<u32>> = FxHashMap::default();
        if !removed.is_empty() {
            let names: FxHashSet<&[u8]> = names.map(record_name).collect();
            // From the last: the first is taken first.
            for &offset in removed.iter().rev() {
                let Ok(record) = record_at(global, offset) else { continue };
                if let Some(&name) = global_name(record).ok().and_then(|name| names.get(name)) {
                    places.entry((name, record.len())).or_default().push(offset);
                }
            }
        }
        Self(places)
    }

    /// Write `record` over one that left, or append it. `rewritten` gets
    /// the range of an old record whose bytes change.
    pub fn place(
        &mut self,
        global: &mut Vec<u8>,
        name: &'a [u8],
        record: &[u8],
        rewritten: &mut Vec<Range<usize>>,
    ) -> Result<u32> {
        let Some(offset) = self.0.get_mut(&(record_name(name), record.len())).and_then(Vec::pop) else {
            let offset = u32::try_from(global.len()).context("PDB symbols size overflow")?;
            global.extend_from_slice(record);
            return Ok(offset);
        };
        let range = offset as usize..offset as usize + record.len();
        if global[range.clone()] != *record {
            global[range.clone()].copy_from_slice(record);
            rewritten.push(range);
        }
        Ok(offset)
    }
}

/// The ranges of `len` old bytes outside the `rewritten` records.
pub fn kept(mut rewritten: Vec<Range<usize>>, len: usize) -> Vec<Range<usize>> {
    rewritten.retain(|range| range.start < len);
    rewritten.sort_unstable_by_key(|range| range.start);
    let starts = std::iter::once(0).chain(rewritten.iter().map(|range| range.end));
    let ends = rewritten.iter().map(|range| range.start).chain([len]);
    starts.zip(ends).map(|(start, end)| start..end).collect()
}

/// `record` made a global one of `kind`: `words` follow it, then `number`
/// and the name.
pub fn encode_named(record: &mut Vec<u8>, kind: u16, words: [u32; 2], number: u16, name: &[u8]) {
    let size = named_record_size(name);
    record.clear();
    record.resize(size, 0);
    Le::put_at(record, 0, (size - 2) as u16);
    Le::put_at::<u16>(record, 2, kind);
    Le::put_at::<u32>(record, 4, words[0]);
    Le::put_at::<u32>(record, 8, words[1]);
    Le::put_at::<u16>(record, 12, number);
    let name = record_name(name);
    record[14..14 + name.len()].copy_from_slice(name);
}
