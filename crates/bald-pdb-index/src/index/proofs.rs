#[kani::proof]
#[kani::unwind(10)]
fn first_folded_difference_wins() {
    let a: [u8; 9] = kani::any();
    let b: [u8; 9] = kani::any();
    let mut expected = std::cmp::Ordering::Equal;
    for i in 0..9 {
        let x = a[i].to_ascii_lowercase();
        let y = b[i].to_ascii_lowercase();
        if x != y {
            expected = x.cmp(&y);
            break;
        }
    }
    assert_eq!(super::compare_folded(&a, &b), expected);
    kani::cover!(a[0] == b'A' && b[0] == b'a' && a[8] != b[8] && expected.is_gt(), "case tie with different tail");
}

// Two input chunks, each with two shards. At most three candidates
// share a shard. Check every collected index against that bound.
struct Order([u32; 3], usize);
impl FromIterator<u32> for Order {
    fn from_iter<I: IntoIterator<Item = u32>>(indices: I) -> Self {
        let mut out = Self([0; 3], 0);
        for i in indices {
            out.0[out.1] = i;
            out.1 += 1;
        }
        out
    }
}
impl std::ops::Deref for Order {
    type Target = [u32];
    fn deref(&self) -> &[u32] {
        &self.0[..self.1]
    }
}
fn shard_order(buckets: &[[&[u32]; 2]], index: usize) -> Order {
    include!("order.rs")
}

#[kani::proof]
#[kani::unwind(5)]
fn first_owner_across_two_chunks() {
    // Low bit selects one of two shards. Two distinct names may collide.
    let names: [u8; 4] = kani::any();
    // Both chunks contain a collision candidate in shard zero.
    kani::assume(names[0] & 1 == 0 && names[1] & 1 == 0 && names[2] & 1 == 1 && names[3] & 1 == 0);
    let buckets: [[&[u32]; 2]; 2] = [[&[0, 1], &[]], [&[3], &[2]]];
    let mut out = [None; 4];
    for shard in 0..2 {
        let mut seen = [None; 4];
        for &index in shard_order(&buckets, shard).iter() {
            let i = index as usize;
            assert_eq!(usize::from(names[i] & 1), shard);
            let key = usize::from(names[i] & 3);
            let owner = *seen[key].get_or_insert(i);
            assert!(out[i].replace(owner).is_none());
        }
    }
    let i: usize = kani::any();
    kani::assume(i < 4);
    assert_eq!(out[i], names.iter().position(|&x| x & 3 == names[i] & 3));
    kani::cover!(
        out[3] == Some(0) && names[1] & 3 != names[0] & 3 && names[0] & 1 == names[1] & 1,
        "collision then cross-chunk duplicate"
    );
}

// Model the slot table's operations (a probe finds every earlier entry
// with the hash), executing the real collision predicate, owner decision
// and sharded writes. Prefetching is only a hint.
struct Slots<'a> {
    entries: [(u64, u32, &'a [u8]); 4],
    n: usize,
}
impl<'a> Slots<'a> {
    fn with_capacity(len: usize) -> Self {
        assert!(len <= 4);
        Self { entries: [(0, 0, &[]); 4], n: 0 }
    }
    fn find(&self, hash: u64, equal: impl Fn(&[u8]) -> bool) -> Option<u32> {
        for &(key, owner, bytes) in &self.entries[..self.n] {
            if key == hash && equal(bytes) {
                return Some(owner);
            }
        }
        None
    }
    fn insert(&mut self, hash: u64, owner: u32, bytes: &'a [u8]) -> u32 {
        self.entries[self.n] = (hash, owner, bytes);
        self.n += 1;
        owner
    }
}
fn prefetch_ahead(_: &Slots<'_>, _: &[(u64, &[u8])], _: &[u32], _: usize) {}
struct Par(bool);
impl Par {
    fn into_iter(&self, r: std::ops::Range<usize>) -> std::array::IntoIter<usize, 2> {
        assert!(r == (0..2));
        if self.0 { [1, 0] } else { [0, 1] }.into_iter()
    }
}

// Zero is a valid first owner, so inspecting only the result would
// miss a missing write at the first slot. Record all four writes.
struct SharedMut<'a>(super::SharedMut<'a, u32>, std::cell::Cell<u8>);
impl<'a> SharedMut<'a> {
    fn new(s: &'a mut [u32]) -> Self {
        assert!(s.len() == 4);
        s.copy_from_slice(&[u32::MAX; 4]);
        Self(super::SharedMut::new(s), std::cell::Cell::new(0))
    }
    unsafe fn write(&self, index: usize, value: u32) {
        assert!(index < 4 && self.1.get() & (1 << index) == 0);
        self.1.set(self.1.get() | (1 << index));
        // SAFETY: prior writes are disjoint and the array has four slots.
        unsafe { self.0.write(index, value) }
    }
}
#[kani::proof]
#[kani::unwind(4)]
fn collision_owners_compare_complete_names() {
    const SHARDS: usize = 2;
    let par = Par(kani::any());
    let chunk = 2 + usize::from(kani::any::<bool>());
    // The first two distinct names collide. The third is in the
    // other shard, so both schedules perform observable writes.
    let pick = usize::from(kani::any::<bool>());
    let copy = [b'x', if pick == 0 { b'0' } else { b'2' }];
    let storage = [(0u64, &b"x0"[..]), (0, &b"x2"[..]), (1 << 40, &b"x1"[..]), (0, &copy[..])];
    assert!(storage[0].1 != storage[1].1);
    assert!(storage[3].1 == storage[pick].1 && storage[3].1 != storage[1 - pick].1);
    let candidates = &storage;
    // Supply both two-chunk partitions. With a three-row chunk
    // shard one moves to the first bucket. Shard zero has the late
    // duplicate in the second bucket in either partition.
    let (left, right): (&[u32], &[u32]) = if chunk == 3 { (&[2], &[]) } else { (&[], &[2]) };
    let buckets: [[&[u32]; 2]; 2] = [[&[0, 1], left], [&[3], right]];
    let owners = include!("owners.rs");
    assert!(owners.len() == 4);
    // Construction guarantees three distinct suffixes and a copy
    // of one of the two colliding names in the final row.
    assert!(owners[0] == 0 && owners[1] == 1 && owners[2] == 2);
    assert!(owners[3] == pick as u32);
    kani::cover!(chunk == 2 && par.0 && owners[3] == 1, "collision followed by duplicate of second name");
    kani::cover!(chunk == 3 && !par.0 && owners[3] == 0, "uneven split and duplicate of first name");
}

include!("../../tests/proofs/folded.rs");
