//! Direct writes for a fully replaced batch, without copying its page buffers.
use std::fs::File;
use std::io::{self, IoSlice};

type Piece<'a> = (u64, usize, usize, &'a [u8]);

/// Only disjoint pieces in increasing offset order qualify. Overlaps and
/// holes retain the ordinary last-write-wins overlay path.
pub(crate) fn write(file: &File, base: u64, pieces: &[Piece<'_>], zero: &[u8]) -> io::Result<bool> {
    let mut end = 0;
    for &(_, _, start, bytes) in pieces {
        if start != end {
            return Ok(false);
        }
        end += bytes.len();
    }
    if end != zero.len() {
        return Ok(false);
    }
    if pieces.iter().all(|piece| piece.3 == &zero[..piece.3.len()]) {
        return Ok(true);
    }
    let mut vectors: Vec<_> = pieces.iter().map(|piece| IoSlice::new(piece.3)).collect();
    bald_output_patch_write::write_vectored_all_at(file, &mut vectors, base)?;
    Ok(true)
}
