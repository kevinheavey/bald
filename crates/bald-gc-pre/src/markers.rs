//! Which sections refer to a given set of globals, such as `__start_x`.

use bald_gc_edges::GcEdge;
use bald_input_types::GlobalId;

/// Globals in rising order, each with a number, such as that of a section
/// name. `filter` has one bit for each index modulo 64, to rule most globals
/// out before the search.
#[derive(Clone, Copy)]
pub struct Markers<'a> {
    pub rows: &'a [(GlobalId, u32)],
    pub filter: u64,
}

impl Markers<'_> {
    #[inline]
    pub fn name(self, global: GlobalId) -> Option<u32> {
        if self.filter & 1u64 << (global.get() % 64) == 0 {
            return None;
        }
        let mut low = 0;
        let mut high = self.rows.len();
        while low < high {
            let middle = low + (high - low) / 2;
            if self.rows[middle].0.index() < global.index() {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        if low < self.rows.len() && self.rows[low].0.index() == global.index() { Some(self.rows[low].1) } else { None }
    }
}

/// The markers among a file's referenced symbols in words `first..last` of
/// its bitmap: the dense index that its edges give each, which is the rank of
/// its bit, and the marker's number.
pub fn marked_ranks(
    markers: Markers<'_>,
    referenced: &[u64],
    rank: &[u32],
    first_global: usize,
    globals: &[GlobalId],
    first: usize,
    last: usize,
) -> Vec<(u32, u32)> {
    let mut found = Vec::new();
    let mut index = first;
    while index < last {
        let mut bits = referenced[index];
        let mut dense = rank[index];
        while bits != 0 {
            let symbol = index * 64 + bits.trailing_zeros() as usize;
            bits &= bits - 1;
            if symbol >= first_global
                && symbol - first_global < globals.len()
                && let Some(name) = markers.name(globals[symbol - first_global])
            {
                found.push((dense, name));
            }
            dense += 1;
        }
        index += 1;
    }
    found
}

/// The sections `first..last` of a file with an edge to one of these dense
/// indices, once for each such edge, with its marker's number. `dense` holds
/// (file, dense index, number) in rising order of the index.
pub fn referring_sections(
    edges: &[GcEdge],
    offsets: &[u32],
    dense: &[(usize, u32, u32)],
    first: usize,
    last: usize,
) -> Vec<(usize, u32)> {
    let mut found = Vec::new();
    let mut section = first;
    while section < last {
        let mut edge = offsets[section] as usize;
        let end = offsets[section + 1] as usize;
        while edge < end {
            if let Some(index) = edges[edge].global_index()
                && let Some(name) = dense_name(dense, index)
            {
                found.push((section, name));
            }
            edge += 1;
        }
        section += 1;
    }
    found
}

#[inline]
pub fn dense_name(dense: &[(usize, u32, u32)], index: usize) -> Option<u32> {
    let mut low = 0;
    let mut high = dense.len();
    while low < high {
        let middle = low + (high - low) / 2;
        if (dense[middle].1 as usize) < index {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    if low < dense.len() && dense[low].1 as usize == index { Some(dense[low].2) } else { None }
}
