use super::{Inputs, Rec, dedup_result, shard_of};
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

// The sequential scheduler records the shard responsible for each result.
// Two different shards may both publish the same owned offset zero.
static ACTIVE: AtomicUsize = AtomicUsize::new(SHARDS);
static WRITERS: [AtomicUsize; 3] = [const { AtomicUsize::new(SHARDS) }; 3];
const SHARDS: usize = 2;
const SHARD_BITS: u32 = 1;
const MAX_LEN: u32 = u32::MAX >> SHARD_BITS;
type Result<T> = std::result::Result<T, ()>;
type FileRef<'a> = &'a [&'a [u8]];
#[derive(Clone, Copy)]
struct InputSectionId(usize);
impl InputSectionId {
    fn file(self) -> Self {
        Self(0)
    }
    fn section(self) -> Self {
        self
    }
    fn index(self) -> usize {
        self.0
    }
}
fn for_each_fragment(
    file: FileRef<'_>,
    section: InputSectionId,
    _: bool,
    mut emit: impl FnMut(u64, u64, u32),
) -> Result<()> {
    for &byte in file[section.0] {
        emit(u64::from(byte) << 32, u64::from(byte), 1);
    }
    Ok(())
}
// Bounded scratch storage for the nested per-group lists. Every push
// and access is checked. Four slots suffice even for the final prefix.
struct Vec<T, const N: usize = 4> {
    slots: [std::mem::MaybeUninit<T>; N],
    len: usize,
}
impl<T, const N: usize> Vec<T, N> {
    const fn new() -> Self {
        Self { slots: [const { std::mem::MaybeUninit::uninit() }; N], len: 0 }
    }
    fn clear(&mut self) {
        assert!(!std::mem::needs_drop::<T>());
        self.len = 0;
    }
    fn with_capacity(n: usize) -> Self {
        assert!(n <= N);
        Self::new()
    }
    fn push(&mut self, x: T) {
        self.slots[self.len].write(x);
        self.len += 1;
    }
}
impl<T, const N: usize> std::ops::Deref for Vec<T, N> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        // SAFETY: only push changes len, after writing the slot.
        unsafe { self.slots[..self.len].assume_init_ref() }
    }
}
impl<T, const N: usize> std::ops::DerefMut for Vec<T, N> {
    fn deref_mut(&mut self) -> &mut [T] {
        // SAFETY: same initialized prefix, exclusively borrowed.
        unsafe { self.slots[..self.len].assume_init_mut() }
    }
}
impl<'a, T, const N: usize> IntoIterator for &'a Vec<T, N> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<T, const N: usize> FromIterator<T> for Vec<T, N> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut v = Self::new();
        for x in iter {
            v.push(x);
        }
        v
    }
}
struct Group {
    shards: Vec<Vec<Rec, 2>, 2>,
    meta: Vec<u32, 2>,
    counts: Vec<u32, 2>,
}
// The production group's contract: records shard by shard, input order kept
// within a shard, and each fragment's word in input order.
impl Group {
    fn sorted(records: &[Rec], counts: Vec<u32, 2>) -> Self {
        let mut shards: Vec<Vec<Rec, 2>, 2> = Vec::new();
        for _ in 0..SHARDS {
            shards.push(Vec::new());
        }
        let mut meta = Vec::new();
        for rec in records {
            let shard = shard_of::<SHARDS>(rec.h);
            meta.push(rec.len << SHARD_BITS | shard as u32);
            shards[shard].push(*rec);
        }
        Self { shards, meta, counts }
    }
    fn shard(&self, shard: usize) -> &[Rec] {
        &self.shards[shard]
    }
}
struct Grouped {
    groups: Vec<Group>,
    frag_start: Vec<usize>,
    meta: [u32; 3],
}
mod scanner {
    use super::{FileRef, Group, InputSectionId, MAX_LEN, Rec, Result, for_each_fragment};
    type Vec<T> = super::Vec<T, 2>;
    include!("scan_group.rs");
    pub(super) fn group(data: FileRef<'_>, inputs: &[InputSectionId], i: usize) -> Result<Group> {
        Ok(scan_group(&[data], inputs, i..i + 1)?.unwrap())
    }
}
struct Par;
impl Par {
    fn iter<'a, T>(&self, rows: &'a Vec<T>) -> impl Iterator<Item = &'a T> {
        rows.iter()
    }
    fn into_iter(&self, range: std::ops::Range<usize>) -> impl Iterator<Item = usize> {
        range.inspect(|&sh| ACTIVE.store(sh, Relaxed))
    }
}
struct UninitVec<T>([Cell<Option<T>>; 3]);
impl<T: Copy> UninitVec<T> {
    fn new(n: usize) -> Self {
        assert!(n == 3);
        Self([const { Cell::new(None) }; 3])
    }
    fn prefault(&mut self, _: &Par) {
        // The production path returns before touching any of these slots.
        assert!(self.0.len() * size_of::<T>() < 2 * 4096);
    }
    fn writer(&mut self) -> &Self {
        self
    }
    unsafe fn write(&self, i: usize, x: T) {
        assert!(self.0[i].replace(Some(x)).is_none());
        WRITERS[i].store(ACTIVE.load(Relaxed), Relaxed);
    }
    unsafe fn assume_init(self) -> [T; 3] {
        self.0.map(|x| x.into_inner().unwrap())
    }
}
fn scan(data: FileRef<'_>) -> Result<Grouped> {
    type Vec<T> = self::Vec<T, 4>;
    let par = Par;
    let merge_inputs = [InputSectionId(0), InputSectionId(1), InputSectionId(2)];
    let mut groups = Vec::with_capacity(3);
    for i in 0..3 {
        groups.push(scanner::group(data, &merge_inputs, i)?);
    }
    Ok(include!("publish.rs"))
}

// Only one distinct byte per shard. Compare the actual byte for duplicates.
struct LongTable<'a>(Option<&'a [u8]>);
impl<'a> LongTable<'a> {
    fn with_capacity(_: usize) -> Self {
        Self(None)
    }
    fn prefetch(&self, _: u64) {}
    fn get_or_insert<const ALIGN: bool>(
        &mut self,
        key: (u64, u64),
        fragment: &'a [u8],
        align: u64,
        local: &mut u64,
    ) -> (u64, bool) {
        assert!(align == 1 && !ALIGN && key.1 == u64::from(fragment[0]));
        if let Some(first) = self.0 {
            assert!(first == fragment);
            return (0, false);
        }
        self.0 = Some(fragment);
        let out = *local;
        *local += fragment.len() as u64;
        (out, true)
    }
}
// This path records offsets only. Coalescing is a separate mode.
struct MergeWrite<'a> {
    _fragment: &'a [u8],
}
impl<'a> MergeWrite<'a> {
    fn new(_: &'a [u8], _: u32) -> Self {
        panic!("no coalescing")
    }
    unsafe fn push_coalesced(self, _: &mut Vec<Self>, _: usize) {
        unreachable!()
    }
}
struct ShardOut<'a> {
    sizes: [u64; 1],
    aligns: [u64; 1],
    writes: Option<Vec<Vec<MergeWrite<'a>>>>,
}
fn dedup<'link>(grouped: &Grouped, inputs: Inputs<'_, 'link>) -> ([u32; 3], Vec<ShardOut<'link>>) {
    // Both shards contribute to a single output section.
    macro_rules! vec {
        ($value:expr; $n:expr) => {{
            assert!($n == 1);
            [$value]
        }};
    }
    let par = &Par;
    let capacity = &[2];
    let keep_writes = false;
    include!("dedup.rs")
}

#[kani::proof]
#[kani::unwind(4)]
fn empty_group_preserves_each_fragment_and_shard() {
    // Reverse shard order in the first group. Both result words are
    // identical, so only the recorded writer reveals a swapped pair.
    let a = 1u8;
    let b = u8::from(kani::any::<bool>());
    let data: [&[u8]; 3] = [&[a, 1 - a], &[], &[b]];
    let grouped = scan(&data).unwrap();
    assert!(grouped.frag_start.len() == 4);
    assert!(grouped.frag_start[0] == 0 && grouped.frag_start[1] == 2);
    assert!(grouped.frag_start[2] == 2 && grouped.frag_start[3] == 3);
    let (words, shards) = dedup(&grouped, Inputs { name: &[0; 3], align: &[1; 3], data: &data });
    for (i, byte) in [a, 1 - a, b].into_iter().enumerate() {
        assert!(grouped.meta[i] == 2 + u32::from(byte));
        assert!(WRITERS[i].load(Relaxed) == usize::from(byte));
        assert!(words[i] == if i < 2 { 1 << 31 } else { 0 });
    }
    for sh in 0..2 {
        assert!(shards[sh].sizes[0] == 1 && shards[sh].aligns[0] == 1 && shards[sh].writes.is_none());
        for (index, group) in grouped.groups.iter().enumerate() {
            for rec in group.shard(sh) {
                assert!(rec.input as usize == index);
                assert!(rec.fragment == rec.in_off && rec.len == 1);
                assert!(usize::from(data[index][rec.in_off as usize]) == sh);
                assert!(u64::from(sh as u32) == rec.h2);
            }
        }
    }
    kani::cover!(b == 1);
    kani::cover!(b == 0);
}
