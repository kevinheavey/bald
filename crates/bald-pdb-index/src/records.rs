//! Read CodeView records from the retained runs of a symbol stream and
//! any contiguous records a patch has appended to it.
use anyhow::{Context, Result};
use bald_par::Once;

// A record's length word does not count itself.
const MAX: usize = u16::MAX as usize + 2;

struct Run<'a> {
    start: usize,
    bytes: &'a [u8],
    crossing: Once<Vec<u8>>,
}

/// The old records as they lie in the MSF. Consecutive pages are typically
/// contiguous up to the next free page map, spanning many MiB.
pub struct Runs<'a> {
    runs: Vec<Run<'a>>,
    len: usize,
}

impl<'a> Runs<'a> {
    /// File ranges in stream order. For very fragmented streams prefer
    /// gathering the bytes once. This bounds the additional memory for
    /// records straddling runs to 1/8 of the stream plus eight boundaries.
    pub fn new(file: &'a [u8], ranges: &[(usize, usize)]) -> Option<Self> {
        let size = ranges.iter().try_fold(0usize, |n, &(_, len)| n.checked_add(len))?;
        if ranges.len() > size / (16 * MAX) + 8 {
            return None;
        }
        let mut len = 0usize;
        let mut runs = Vec::new();
        for &(at, size) in ranges {
            let bytes = file.get(at..at.checked_add(size)?)?;
            if !bytes.is_empty() {
                runs.push(Run { start: len, bytes, crossing: Once::new() });
                len = len.checked_add(size)?;
            }
        }
        Some(Self { runs, len })
    }

    fn at(&self, at: usize) -> Option<&[u8]> {
        let i = self.runs.partition_point(|r| r.start <= at).checked_sub(1)?;
        let run = &self.runs[i];
        let offset = at - run.start;
        if let Some(record) = record(&run.bytes[offset..]) {
            return Some(record);
        }
        // Keep enough around this boundary for any record starting
        // in this run. Even the length word can cross the boundary.
        let start = run.bytes.len().saturating_sub(MAX);
        let offset = offset.checked_sub(start)?;
        let bytes = run.crossing.get_or_init(|| {
            let mut out = Vec::with_capacity(2 * MAX);
            out.extend_from_slice(&run.bytes[start..]);
            let mut left = MAX;
            for next in &self.runs[i + 1..] {
                let take = left.min(next.bytes.len());
                out.extend_from_slice(&next.bytes[..take]);
                left -= take;
                if left == 0 {
                    break;
                }
            }
            out
        });
        record(&bytes[offset..])
    }
}

fn record(bytes: &[u8]) -> Option<&[u8]> {
    let len = u16::from_le_bytes(*bytes.first_chunk()?) as usize;
    bytes.get(..len + 2)
}

/// A symbol stream, optionally still backed by its original pages.
/// The split between old and added bytes is always a record boundary.
#[derive(Clone, Copy)]
pub struct Records<'a> {
    prefix: Option<&'a Runs<'a>>,
    data: &'a [u8],
}

impl<'a> Records<'a> {
    pub fn new(prefix: Option<&'a Runs<'a>>, data: &'a [u8]) -> Self {
        Self { prefix, data }
    }

    pub fn prefix_len(self) -> usize {
        self.prefix.map_or(0, |p| p.len)
    }

    pub fn at(self, offset: u32) -> Result<&'a [u8]> {
        let at = offset as usize;
        let item = match self.prefix {
            Some(p) if at < p.len => p.at(at),
            _ => self.data.get(at - self.prefix_len()..).and_then(record),
        };
        item.context("global hash entry outside the records")
    }
}

impl<'a> From<&'a [u8]> for Records<'a> {
    fn from(data: &'a [u8]) -> Self {
        Self::new(None, data)
    }
}
