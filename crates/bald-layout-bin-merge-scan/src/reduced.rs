//! A program for the Aeneas fork. Not for `main`.
#![allow(dead_code)]
/// The runs of equal items.
pub fn r(xs: &[u32]) -> Vec<u32> {
    let runs = xs.chunk_by(|a, b| a == b).filter(|run| run.len() >= 2);
    runs.map(|run| run[0]).collect()
}

/// From another crate, the addition comes out as `core.intrinsics.add_with_overflow`.
fn each(n: u32, mut emit: impl FnMut(u32)) {
    for x in 0..n {
        emit(x);
    }
}
pub fn a(n: u32) -> [u32; 8] {
    let mut counts = [0u32; 8];
    each(n, |x| counts[(x % 8) as usize] += 1);
    counts
}
