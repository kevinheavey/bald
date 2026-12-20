use super::{Decision, Entry, decode_rows, replace};
use std::cell::Cell;

// Observe stores by their destination address, independent of decode's
// ordinal and the row contents. Verify the parallel fill covers every slot once.
pub(super) struct Trace {
    base: usize,
    mask: Cell<u8>,
}
impl Trace {
    pub(super) fn new<V>(slots: &[Entry<'_, V>]) -> Self {
        assert_eq!(slots.len(), 4);
        Self { base: slots.as_ptr().addr(), mask: Cell::new(0) }
    }
    pub(super) fn record<V>(&self, slot: &mut Entry<'_, V>) {
        let index = (std::ptr::from_mut(slot).addr() - self.base) / size_of_val(slot);
        assert!(index < 4);
        let bit = 1 << index;
        assert_eq!(self.mask.get() & bit, 0);
        self.mask.set(self.mask.get() | bit);
    }
    pub(super) fn check(&self) {
        assert_eq!(self.mask.get(), 15);
    }
}

fn key(row: u8) -> &'static [u8] {
    if row == 0 { b"a" } else { b"b" }
}

// Hashing itself belongs to rustc_hash. Supply distinguishable hashes
// so a stale or mispaired hash slot fails independently of key equality.
fn key_hash(path: &[u8]) -> u64 {
    u64::from(path[0])
}

#[kani::proof]
#[kani::stub(super::hash, key_hash)]
#[kani::unwind(5)]
fn both_chunks_initialize_even_skipped_and_invalid_rows() {
    check_decoded_rows(2);
}

#[kani::proof]
#[kani::stub(super::hash, key_hash)]
#[kani::unwind(5)]
fn serial_collection_decodes_skipped_and_invalid_rows() {
    check_decoded_rows(1);
}

fn check_decoded_rows(threads: usize) {
    let rows: [u8; 4] = kani::any();
    let result = decode_rows(4, threads, |i| match rows[i] {
        0 | 1 => Decision::Index((key(rows[i]), i as u8)),
        2 => Decision::Skip,
        _ => Decision::Invalid,
    });
    let valid = rows.iter().all(|&r| r <= 2);
    assert_eq!(result.is_some(), valid);
    kani::cover!(rows[0] > 2 && rows[2] == 0, "invalid in first chunk");
    kani::cover!(rows[3] > 2 && rows[0] == 0, "invalid in second chunk");
    if let Some((entries, hashes)) = result {
        assert_eq!(entries.len(), 4);
        let i = kani::any_where(|i: &usize| *i < 4);
        if rows[i] == 2 {
            assert!(entries[i].is_none());
            assert_eq!(hashes[i], 0);
        } else {
            let (path, value) = entries[i].unwrap();
            assert_eq!(value as usize, i);
            assert_eq!(path[0], key(rows[i])[0]);
            assert_eq!(hashes[i], key_hash(path));
        }
        kani::cover!(rows[0] == 1 && rows[3] == 1 && rows[2] == 2, "cross-chunk duplicate with skip");
    }
}

// Model only the external hash table's lookup and insertion. All keys
// collide in shard zero, so equality still has to compare the paths.
struct Linear {
    slots: [(u64, u32); 2],
    len: usize,
}
impl Linear {
    fn find_mut(&mut self, hash: u64, mut same: impl FnMut(&(u64, u32)) -> bool) -> Option<&mut (u64, u32)> {
        self.slots[..self.len].iter_mut().find(|slot| slot.0 == hash && same(slot))
    }
    fn insert_unique(&mut self, hash: u64, entry: (u64, u32), rehash: impl Fn(&(u64, u32)) -> u64) {
        assert_eq!(rehash(&entry), hash);
        self.slots[self.len] = entry;
        self.len += 1;
    }
}

// Four entries generate at most three replacements. Check that bound
// before each append without involving the allocator in the proof.
struct Pairs {
    rows: [(usize, usize); 3],
    len: usize,
}

impl Pairs {
    fn push(&mut self, pair: (usize, usize)) {
        self.rows[self.len] = pair;
        self.len += 1;
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn colliding_paths_keep_the_last_serial_row() {
    let rows: [u8; 4] = kani::any();
    let mut entries: [_; 4] = std::array::from_fn(|i| (rows[i] < 2).then(|| (key(rows[i]), (i, 0u8))));
    let mut table = Linear { slots: [(0, 0); 2], len: 0 };
    let hashes = [0; 4];
    let mut pairs = Pairs { rows: [(0, 0); 3], len: 0 };
    (|| {
        for at in 0..4 {
            index_row!(entries, hashes, at, table, pairs);
        }
        Some(())
    })()
    .unwrap();
    let count = pairs.len;
    for &pair in &pairs.rows[..count] {
        replace(&mut entries, pair, &|value| value.1 += 1);
    }
    let mut latest = [None; 2];
    let mut counts = [0; 2];
    for (i, &row) in rows.iter().enumerate() {
        if row < 2 {
            latest[row as usize] = Some(i);
            counts[row as usize] += 1;
        }
    }
    for i in 0..4 {
        let k = rows[i] as usize;
        if k < 2 && latest[k] == Some(i) {
            assert_eq!(entries[i].unwrap().1, (i, u8::from(counts[k] > 1)));
            assert!(table.slots[..table.len].iter().any(|&(_, at)| at as usize == i));
        } else {
            assert!(entries[i].is_none());
        }
    }
    assert_eq!(table.len, latest.iter().flatten().count());
    kani::cover!(count == 3, "four equal paths");
    kani::cover!(rows[0] == 0 && rows[3] == 0 && table.len == 2, "collision across chunks");
}
