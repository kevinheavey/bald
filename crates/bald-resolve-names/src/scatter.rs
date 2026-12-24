//! Sorts the names of a file by shard, and keeps their order within one.

/// The number of shards.
pub const SHARDS: usize = 16;

/// The global names of one file. A shard gets an entry `T` for each of its names.
pub trait Rows<T> {
    /// The shard of a name, while the names are counted.
    fn counted(&mut self, row: usize) -> usize;
    /// The same afterwards, in the order of the file, with its entry.
    fn next(&mut self, row: usize) -> Row<T>;
}

/// A name on its way to its shard.
pub struct Row<T> {
    pub shard: usize,
    /// What the slot of the name holds until it has a number, zero if nothing.
    pub slot: u32,
    pub entry: T,
}

/// How many names each shard has.
#[inline(always)]
pub fn count_shards<T, R: Rows<T>>(rows: &mut R, count: usize) -> [u32; SHARDS] {
    let mut counts = [0; SHARDS];
    for row in 0..count {
        counts[rows.counted(row)] += 1;
    }
    counts
}

/// Give each name its place. Shard `s` owns `offsets[s]..offsets[s + 1]` of
/// `sorted`, and has its names in the order of the file. Returns the shards
/// with a name whose slot stays empty.
#[inline(always)]
pub fn scatter<T, R: Rows<T>>(
    rows: &mut R,
    count: usize,
    offsets: &[u32; SHARDS + 1],
    sorted: &mut [T],
    slots: &mut [u32],
) -> u16 {
    let mut cursor = *offsets;
    let mut empty = 0;
    #[expect(clippy::needless_range_loop, reason = "Aeneas translates ranges")]
    for row in 0..count {
        let Row { shard, slot, entry } = rows.next(row);
        let at = cursor[shard];
        cursor[shard] = at + 1;
        if slot == 0 {
            empty |= 1 << shard;
        } else {
            slots[row] = slot;
        }
        sorted[at as usize] = entry;
    }
    empty
}
