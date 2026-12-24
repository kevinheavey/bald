//! Sorts the names of a file by shard, and keeps their order within one.

/// The number of shards.
pub const SHARDS: usize = 16;

/// The global names of one file.
pub trait Rows {
    /// The shard of a name, while the names are counted.
    fn counted(&mut self, row: usize) -> usize;
    /// The same afterwards.
    fn shard(&self, row: usize) -> usize;
    fn place(&mut self, row: usize, at: usize);
}

/// How many names each shard has.
#[inline(always)]
pub fn count_shards<R: Rows>(rows: &mut R, count: usize) -> [u32; SHARDS] {
    let mut counts = [0; SHARDS];
    for row in 0..count {
        counts[rows.counted(row)] += 1;
    }
    counts
}

/// Give each name its place. Shard `s` owns `offsets[s]..offsets[s + 1]`, and
/// has its names in the order of the file.
#[inline(always)]
pub fn scatter<R: Rows>(rows: &mut R, count: usize, offsets: &[u32; SHARDS + 1]) {
    let mut cursor = *offsets;
    for row in 0..count {
        let shard = rows.shard(row);
        let at = cursor[shard];
        cursor[shard] = at + 1;
        rows.place(row, at as usize);
    }
}
