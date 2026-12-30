//! A program for the Aeneas fork. Not for `main`.
#![allow(dead_code)]
/// The runs of equal items.
pub fn r(xs: &[u32]) -> Vec<u32> {
    let runs = xs.chunk_by(|a, b| a == b).filter(|run| run.len() >= 2);
    runs.map(|run| run[0]).collect()
}
