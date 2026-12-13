use super::{GcEdge, GcFileEdges, rank_and_renumber};
use anyhow::{Context, Result};

/// Cursor-only writer for an edge table sized from the parser's relocation
/// count.
pub(super) struct EdgeWriter<'a> {
    edges: &'a mut [GcEdge],
    initialized: usize,
}

impl<'a> EdgeWriter<'a> {
    pub(super) fn new(edges: &'a mut [GcEdge]) -> Self {
        Self { edges, initialized: 0 }
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.initialized
    }

    #[inline]
    pub(super) fn push(&mut self, edge: GcEdge) {
        debug_assert!(self.initialized < self.edges.len());
        // SAFETY: the parser's `alloc_rela_count` reserves one slot for every
        // relocation this pass can emit; this cursor advances exactly once
        // per emitted edge and never exposes the uninitialized suffix.
        unsafe { *self.edges.get_unchecked_mut(self.initialized) = edge };
        self.initialized += 1;
    }
}

/// Sequential writer for the section-offset table. It owns the section
/// cursor, so call sites cannot accidentally publish offsets out of order.
pub(super) struct OffsetWriter<'a> {
    offsets: &'a mut [u32],
    next: usize,
}

impl<'a> OffsetWriter<'a> {
    pub(super) fn new(offsets: &'a mut [u32], section_count: usize) -> Self {
        assert_eq!(offsets.len(), section_count + 1);
        Self { offsets, next: 0 }
    }

    #[inline]
    pub(super) fn begin_section(&mut self, edge_count: usize) {
        debug_assert!(self.next + 1 < self.offsets.len());
        // SAFETY: `next` begins at zero, advances once per input section, and
        // construction reserves one additional sentinel entry.
        unsafe { *self.offsets.get_unchecked_mut(self.next) = edge_count as u32 };
        self.next += 1;
    }

    pub(super) fn finish(self, edges: EdgeWriter<'a>) -> Result<Complete<'a>> {
        // The final count bounds all earlier starts, including chunk-local
        // starts. Check it once before publishing the directory.
        let end = edge_end(edges.initialized)?;
        anyhow::ensure!(self.next + 1 == self.offsets.len(), "incomplete GC section directory");
        self.offsets[self.next] = end;
        Ok(Complete { edges: &mut edges.edges[..edges.initialized], offsets: self.offsets })
    }
}

fn edge_end(count: usize) -> Result<u32> {
    u32::try_from(count).context("GC edge count exceeds u32")
}

/// Both columns borrow their original arena allocations. The only mutation
/// left before publication is replacing global symbol IDs with dense ranks.
pub(super) struct Complete<'a> {
    edges: &'a mut [GcEdge],
    offsets: &'a [u32],
}

impl<'a> Complete<'a> {
    pub(super) fn renumber(self, referenced: &[u64], rank: &mut [u32]) -> GcFileEdges<'a> {
        rank_and_renumber(referenced, rank, self.edges);
        // SAFETY: the serial or ordered chunk scan resolves local targets
        // against the input's sections. Its monotone starts and checked end
        // still describe this prefix because renumbering only changes globals.
        unsafe { GcFileEdges::built(self.edges, self.offsets, self.offsets.len() - 1) }
    }
}

#[test]
fn edge_end_is_checked_before_offsets_are_published() {
    assert_eq!(edge_end(u32::MAX as usize).unwrap(), u32::MAX);
    #[cfg(target_pointer_width = "64")]
    assert!(edge_end(u32::MAX as usize + 1).is_err());
}
