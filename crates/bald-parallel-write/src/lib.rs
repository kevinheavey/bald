//! Disjoint parallel writes. Workers may share a mutable allocation when
//! every write is in bounds and no two live writes overlap; uninitialized
//! storage may become `T` only after every exposed slot has been written
//! exactly once. Call sites document the domain facts that prove this.

pub mod image;
pub mod runs;

use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::ops::Range;

union SeededOnceSlot<S: Copy, T: Copy> {
    seed: S,
    value: T,
}

/// A once-initialized value that overwrites its cold seed's storage with the
/// result, avoiding a seed pointer in hot records.
pub struct SeededOnce<S: Copy, T: Copy> {
    once: bald_par::OnceFlag,
    slot: std::cell::UnsafeCell<SeededOnceSlot<S, T>>,
}

impl<S: Copy, T: Copy> SeededOnce<S, T> {
    #[inline]
    pub const fn new(seed: S) -> Self {
        Self { once: bald_par::OnceFlag::new(), slot: std::cell::UnsafeCell::new(SeededOnceSlot { seed }) }
    }

    #[inline]
    pub fn get(&self) -> Option<T> {
        self.once.is_completed().then(|| {
            // SAFETY: completion publishes the initialized `value` member.
            unsafe { (*self.slot.get()).value }
        })
    }

    #[inline]
    pub fn get_or_init(&self, build: impl FnOnce(S) -> T + Send) -> T
    where
        S: Send + Sync,
        T: Send + Sync,
    {
        self.once.call_once(|| {
            // SAFETY: before the initializer completes, `new`'s seed is the
            // active member. `Once` admits exactly one initializer.
            let seed = unsafe { (*self.slot.get()).seed };
            let value = build(seed);
            // SAFETY: this is the unique write and `Once` publishes it.
            unsafe { (*self.slot.get()).value = value };
        });
        // SAFETY: returning from `call_once` observes the initialized member.
        unsafe { (*self.slot.get()).value }
    }
}

// SAFETY: `Once` serializes the only union-member transition and publishes it
// before readers can observe completion. Both possible active members are
// themselves safe to share.
unsafe impl<S: Copy + Sync, T: Copy + Sync> Sync for SeededOnce<S, T> {}

/// A lifetime-tracked mutable slice shared by disjoint parallel writers.
pub struct SharedMut<'a, T> {
    ptr: *mut T,
    len: usize,
    borrow: PhantomData<&'a mut [T]>,
}

impl<'a, T> SharedMut<'a, T> {
    #[inline]
    pub fn new(slice: &'a mut [T]) -> Self {
        Self { ptr: slice.as_mut_ptr(), len: slice.len(), borrow: PhantomData }
    }

    #[inline(always)]
    pub fn len(self) -> usize {
        self.len
    }

    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub fn as_mut_ptr(self) -> *mut T {
        self.ptr
    }

    /// Borrow one in-bounds range owned by the current writer.
    ///
    /// # Safety
    ///
    /// `range` must be in bounds and must not overlap any concurrent access.
    #[inline(always)]
    pub unsafe fn range(self, range: Range<usize>) -> &'a mut [T] {
        debug_assert!(range.start <= range.end && range.end <= self.len);
        // SAFETY: bounds and disjointness are the caller's contract.
        unsafe { std::slice::from_raw_parts_mut(self.ptr.add(range.start), range.end - range.start) }
    }

    /// Write one in-bounds slot owned by the current writer.
    ///
    /// # Safety
    ///
    /// `index` must be in bounds and its slot must not overlap any concurrent
    /// access. If the old value is initialized, the caller is also responsible
    /// for whether overwriting it without dropping is valid.
    #[inline(always)]
    pub unsafe fn write(&self, index: usize, value: T) {
        debug_assert!(index < self.len);
        // SAFETY: bounds and disjointness are the caller's contract.
        unsafe { self.ptr.add(index).write(value) };
    }
}

impl<T> Copy for SharedMut<'_, T> {}

impl<T> Clone for SharedMut<'_, T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

// SAFETY: moving or sharing the capability does not access `T`. All access is
// behind methods whose contracts require in-bounds, disjoint writes, and `T`
// itself may be transferred between threads.
unsafe impl<T: Send> Send for SharedMut<'_, T> {}
unsafe impl<T: Send> Sync for SharedMut<'_, T> {}

/// `slots` for several threads to load and store. A relaxed access compiles to
/// the plain one, and two threads meeting at one slot is no longer undefined.
#[inline]
pub fn atomic_u32s(slots: &mut [u32]) -> &[std::sync::atomic::AtomicU32] {
    // SAFETY: the types have one layout, and the exclusive borrow leaves only
    // atomic accesses while the result lives.
    unsafe { &*(std::ptr::from_mut(slots) as *const [std::sync::atomic::AtomicU32]) }
}

/// A vector whose slots are allocated but deliberately uninitialized.
pub struct UninitVec<T> {
    slots: Vec<MaybeUninit<T>>,
}

impl<T> UninitVec<T> {
    #[inline]
    pub fn new(len: usize) -> Self {
        Self::with_spare::<0>(len)
    }

    /// Allocate `len` uninitialized slots, leaving capacity for later pushes.
    /// The spare tail never becomes part of the initialization contract.
    #[inline]
    pub fn with_spare<const SPARE: usize>(len: usize) -> Self {
        let capacity = len.checked_add(SPARE).expect("uninitialized vector capacity overflow");
        let mut slots = Vec::with_capacity(capacity);
        // Matching the requested capacity lets the optimizer eliminate the
        // reserve check even with spare slots. No element bytes are written.
        slots.resize_with(capacity, MaybeUninit::uninit);
        slots.truncate(len);
        Self { slots }
    }

    #[inline]
    pub fn writer(&mut self) -> SharedInit<'_, T> {
        SharedInit { slots: SharedMut::new(&mut self.slots) }
    }

    /// Exclusive access to the slots, excluding spare capacity.
    pub fn slots_mut(&mut self) -> &mut [MaybeUninit<T>] {
        &mut self.slots
    }

    /// Convert the allocation after every slot has been initialized.
    ///
    /// # Safety
    ///
    /// Every slot must contain a valid `T`, and all writers must have finished.
    #[inline]
    pub unsafe fn assume_init(self) -> Vec<T> {
        let (ptr, len, capacity) = self.slots.into_raw_parts();
        // SAFETY: `MaybeUninit<T>` has the same layout as `T`; the caller
        // guarantees initialization and the writer borrow has ended.
        unsafe { Vec::from_raw_parts(ptr.cast(), len, capacity) }
    }
}

/// Shared write access to the slots of an [`UninitVec`].
pub struct SharedInit<'a, T> {
    slots: SharedMut<'a, MaybeUninit<T>>,
}

impl<T> Copy for SharedInit<'_, T> {}

impl<T> Clone for SharedInit<'_, T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> SharedInit<'_, T> {
    #[inline]
    pub fn new(slots: &mut [MaybeUninit<T>]) -> SharedInit<'_, T> {
        SharedInit { slots: SharedMut::new(slots) }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Initialize one slot owned by the current writer.
    ///
    /// # Safety
    ///
    /// `index` must be in bounds, no other writer may access that slot, and the
    /// slot must not already contain a value requiring drop.
    #[inline(always)]
    pub unsafe fn write(&self, index: usize, value: T) {
        // SAFETY: forwarded from the caller; wrapping makes arbitrary old bytes
        // a valid `MaybeUninit<T>` value.
        unsafe { self.slots.write(index, MaybeUninit::new(value)) };
    }
}

/// Concatenate `parts` in order, reserving the whole output before copying.
/// Large inputs distribute their copies across the pool.
pub fn par_flatten<T: Send>(par: &bald_par::Par, parts: Vec<Vec<T>>) -> Vec<T> {
    par_flatten_with_capacity(par, parts, 0)
}

/// Like [`par_flatten`], leaving room to append up to `capacity` total elements.
pub fn par_flatten_with_capacity<T: Send>(par: &bald_par::Par, parts: Vec<Vec<T>>, capacity: usize) -> Vec<T> {
    use rayon::prelude::*;
    if parts.iter().all(Vec::is_empty) {
        return Vec::with_capacity(capacity);
    }
    let offsets = run_offsets(parts.iter().map(Vec::len));
    let total = *offsets.last().unwrap();
    let mut out = Vec::with_capacity(capacity.max(total));
    // For small batches the dispatch alone costs more than the moves.
    // A single worker can always use the bulk copy in Vec::append.
    if total < PARALLEL_APPEND || rayon::current_num_threads() == 1 {
        for mut part in parts {
            out.append(&mut part);
        }
        return out;
    }
    let runs = par.into_iter(parts).map(Vec::into_iter);
    par.extend(&mut out, runs::ordered(runs, &|i| offsets[i]));
    out
}

/// Concatenate `parts` in order with bulk copies, on several threads.
pub fn par_concat<T: Copy + Send + Sync>(par: &bald_par::Par, parts: &[Vec<T>]) -> Vec<T> {
    use rayon::prelude::*;
    let mut out = UninitVec::new(parts.iter().map(Vec::len).sum());
    let mut rest = out.slots_mut();
    let mut targets = Vec::with_capacity(parts.len());
    for part in parts {
        let (target, others) = rest.split_at_mut(part.len());
        targets.push(target);
        rest = others;
    }
    par.into_iter(targets).zip(parts).for_each(|(target, part)| {
        target.write_copy_of_slice(part);
    });
    // SAFETY: the targets are as long as the parts and cover all slots, and each was written.
    unsafe { out.assume_init() }
}

/// Append `bytes` to `out`, a large copy across the pool.
pub fn append_bytes(par: &bald_par::Par, out: &mut Vec<u8>, bytes: &[u8]) {
    use rayon::prelude::*;
    const CHUNK: usize = 1 << 20;
    if bytes.len() < 4 * CHUNK || rayon::current_num_threads() == 1 {
        out.extend_from_slice(bytes);
        return;
    }
    out.reserve(bytes.len());
    let room = &mut out.spare_capacity_mut()[..bytes.len()];
    (par.chunks_mut(room, CHUNK).zip(par.chunks(bytes, CHUNK))).for_each(|(room, bytes)| {
        room.write_copy_of_slice(bytes);
    });
    // SAFETY: the chunks, each copied whole, cover the added length.
    unsafe { out.set_len(out.len() + bytes.len()) };
}

/// A run of known length, for [`runs`], from an iterator that does not state
/// its own: the wrong length panics there.
pub struct Exactly<I>(pub I, pub usize);
impl<I: Iterator> Iterator for Exactly<I> {
    type Item = I::Item;
    fn next(&mut self) -> Option<I::Item> {
        let item = self.0.next()?;
        self.1 = self.1.checked_sub(1).expect("a run is longer than it was to be");
        Some(item)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.1, Some(self.1))
    }
}
impl<I: Iterator> ExactSizeIterator for Exactly<I> {}

#[test]
fn appended_bytes_and_counted_runs_are_those_given() {
    bald_test_support_par::par(|par| {
        for size in [0, 5, (4 << 20) - 1, (4 << 20) + 3] {
            let bytes: Vec<u8> = (0..size).map(|at| (at % 251) as u8).collect();
            let mut out = vec![7; 3];
            append_bytes(par, &mut out, &bytes);
            assert!(out[..3] == [7; 3] && out[3..] == bytes);
        }
    });
    let even = Exactly((0..10).filter(|n| n % 2 == 0), 5);
    assert_eq!((even.len(), even.collect::<Vec<_>>()), (5, vec![0, 2, 4, 6, 8]));
}

fn run_offsets(lengths: impl ExactSizeIterator<Item = usize>) -> Vec<usize> {
    let mut offsets = Vec::with_capacity(lengths.len() + 1);
    let mut total = 0usize;
    offsets.push(total);
    for len in lengths {
        // Even zero-sized elements must fit the destination length.
        total = total.checked_add(len).expect("combined run length overflow");
        offsets.push(total);
    }
    offsets
}

#[inline(always)]
fn ordinal_starts<const BLOCK: usize>(words: &[u64], block_counts: &[usize]) -> (Vec<usize>, usize) {
    let mut starts = Vec::with_capacity(words.len());
    let mut rank = 0usize;
    for (block, &count) in words.chunks(BLOCK).zip(block_counts) {
        let mut at = rank;
        for word in block {
            starts.push(at);
            at += word.count_ones() as usize;
        }
        rank += count;
    }
    (starts, rank)
}

#[inline(always)]
fn ordinal_rank(words: &[u64], starts: &[usize], ordinal: usize) -> usize {
    let below = words[ordinal / 64] & ((1u64 << (ordinal % 64)) - 1);
    starts[ordinal / 64] + below.count_ones() as usize
}

/// The word and the bit that stand for an ordinal.
#[inline(always)]
fn ordinal_mark(ordinal: usize) -> (usize, u64) {
    (ordinal / 64, 1 << (ordinal % 64))
}

#[inline(always)]
fn mark_ordinals<T>(words: &[std::sync::atomic::AtomicU64], part: &[(usize, T)]) {
    for &(ordinal, _) in part {
        let (word, bit) = ordinal_mark(ordinal);
        words[word].fetch_or(bit, std::sync::atomic::Ordering::Relaxed);
    }
}

// Every item marks one bit. A smaller population means two items
// share an ordinal. Only the last word can contain padding bits.
#[inline(always)]
fn validate_ordinals(words: &[u64], count: usize, items: usize, total: usize) -> Result<(), &'static str> {
    if count != items {
        return Err("duplicate ordinal");
    }
    if !total.is_multiple_of(64) && words[words.len() - 1] >> (total % 64) != 0 {
        return Err("ordinal outside range");
    }
    Ok(())
}

#[inline(always)]
fn emit_ordinals<T>(
    words: &[u64],
    starts: &[usize],
    part: impl IntoIterator<Item = (usize, T)>,
    mut write: impl FnMut(usize, T),
) {
    for (ordinal, item) in part {
        write(ordinal_rank(words, starts, ordinal), item);
    }
}

/// Merge per-shard items into ordinal order without sorting: a bit per
/// possible ordinal (below `total`) marks each item's, and word popcount
/// prefixes give every item its rank.
///
/// # Panics
///
/// Ordinals must be unique and below `total`. They are stored with the
/// values so the marking and writing passes cannot disagree.
pub fn in_ordinal_order<T: Send + Sync>(par: &bald_par::Par, parts: Vec<Vec<(usize, T)>>, total: usize) -> Vec<T> {
    use rayon::prelude::*;
    use std::sync::atomic::AtomicU64;
    let words: Vec<AtomicU64> = par.into_iter(0..total.div_ceil(64)).map(|_| AtomicU64::new(0)).collect();
    par.iter(&parts).for_each(|part| mark_ordinals(&words, part));
    let words: Vec<u64> = par.into_iter(words).map(AtomicU64::into_inner).collect();
    const BLOCK: usize = 4096;
    let block_counts: Vec<usize> =
        par.chunks(&words, BLOCK).map(|block| block.iter().map(|word| word.count_ones() as usize).sum()).collect();
    let (starts, count) = ordinal_starts::<BLOCK>(&words, &block_counts);
    validate_ordinals(&words, count, parts.iter().map(Vec::len).sum(), total)
        .unwrap_or_else(|message| panic!("{message}"));
    let mut out: Vec<T> = Vec::with_capacity(count);
    let slots = SharedInit::new(&mut out.spare_capacity_mut()[..count]);
    par.into_iter(parts).for_each(|part| {
        emit_ordinals(&words, &starts, part, |rank, item| {
            // SAFETY: the population check proves distinct ranks and
            // each stored ordinal is the same one we marked above.
            unsafe { slots.write(rank, item) };
        });
    });
    // SAFETY: every one of the `count` marked ordinals wrote its slot.
    unsafe { out.set_len(count) };
    out
}

static PREFETCH_AHEAD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Turns lookahead prefetching on or off for the rest of the link. A walk
/// that runs ahead of itself only to issue `prefetch_read` pays for the
/// extra loads and branches on every link but saves misses only when its
/// data is out of cache, so the ELF driver turns it on for large links once
/// expansion has measured the inputs. Off by default; it never changes
/// output.
pub fn set_prefetch_ahead(enabled: bool) {
    PREFETCH_AHEAD.store(enabled, std::sync::atomic::Ordering::Relaxed);
}

/// Whether lookahead prefetching is on (see `set_prefetch_ahead`). Read it
/// once before a walk, not per element.
#[inline]
pub fn prefetch_ahead() -> bool {
    PREFETCH_AHEAD.load(std::sync::atomic::Ordering::Relaxed)
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn prefetch_t0(address: *const i8) {
    use core::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
    // SAFETY: SSE is baseline on x86-64. PREFETCHT0 is a non-faulting
    // cache hint and does not dereference the address.
    unsafe { _mm_prefetch(address, _MM_HINT_T0) };
}

/// Hint at a future slot without loading it or requiring it to be initialized.
/// An empty byte range can start one past the end of the slice.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn prefetch_read_at<T>(values: &[T], index: usize) {
    debug_assert!(index <= values.len());
    prefetch_t0(values.as_ptr().wrapping_add(index).cast());
}

/// A hint to fetch the cache line holding `value`: for walks whose next
/// reads are scattered but known a few steps ahead.
#[inline(always)]
pub fn prefetch_read<T: ?Sized>(value: &T) {
    #[cfg(target_arch = "x86_64")]
    prefetch_t0((value as *const T).cast());
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    // SAFETY: PRFM is a non-faulting cache hint for a live reference. It
    // neither loads a value nor changes the referenced memory.
    unsafe {
        core::arch::asm!(
            "prfm pldl1keep, [{address}]",
            address = in(reg) (value as *const T).cast::<u8>(),
            options(nostack, preserves_flags, readonly),
        );
    }
    #[cfg(not(any(target_arch = "x86_64", all(target_os = "linux", target_arch = "aarch64"))))]
    let _ = value;
}

const PARALLEL_APPEND: usize = 1 << 14;

/// Make room in `list` for `len` items, and then some. A large list moves by
/// every worker: its new pages alone take one thread long.
pub fn reserve_to<T: Send>(par: &bald_par::Par, list: &mut Vec<T>, len: usize) {
    if len <= list.capacity() {
        return;
    }
    let mut room = Vec::with_capacity(len + len / 4);
    if len < PARALLEL_APPEND {
        room.append(list);
    } else {
        par.extend(&mut room, std::mem::take(list));
    }
    *list = room;
}

/// `list.resize(len, value)` for a list that only grows, by every worker.
pub fn grow_to<T: Copy + Send + Sync>(par: &bald_par::Par, list: &mut Vec<T>, len: usize, value: T) {
    reserve_to(par, list, len);
    let more = len.saturating_sub(list.len());
    if more < PARALLEL_APPEND {
        list.resize(list.len() + more, value);
    } else {
        par.extend(list, rayon::iter::repeat_n(value, more));
    }
}

/// Append runs in order, copying them into their reserved ranges in
/// parallel (on `pool` when given): a segment of the extraction drain can
/// queue hundreds of thousands of references.
pub fn append_runs<'r, T: Copy + Send + Sync + 'r>(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    out: &mut std::vec::Vec<T>,
    runs: impl Iterator<Item = &'r [T]>,
) {
    let runs: Vec<&[T]> = runs.filter(|run| !run.is_empty()).collect();
    let total: usize = runs.iter().map(|run| run.len()).sum();
    if total < PARALLEL_APPEND {
        for run in runs {
            out.extend_from_slice(run);
        }
        return;
    }
    let front = std::mem::take(out);
    *out = match pool {
        Some(pool) => par.install_in(pool, |par| append_parallel(par, front, runs)),
        None => append_parallel(par, front, runs),
    };
}

fn append_parallel<T: Copy + Send + Sync>(
    par: &bald_par::Par,
    mut out: std::vec::Vec<T>,
    runs: Vec<&[T]>,
) -> std::vec::Vec<T> {
    use rayon::prelude::*;
    let offsets = run_offsets(runs.iter().map(|run| run.len()));
    runs::extend(par, &mut out, par.into_iter(runs).map(|run| run.iter().copied()), |i| offsets[i]);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uninitialized_slots_take_every_write() {
        for len in [0, 3, 1 << 10] {
            let mut slots = UninitVec::<u32>::new(len);
            let writer = slots.writer();
            for index in 0..len {
                // SAFETY: each slot is written once, by this thread alone.
                unsafe { writer.write(index, index as u32) };
            }
            // SAFETY: every slot was written above.
            let values = unsafe { slots.assume_init() };
            assert!(values.iter().enumerate().all(|(index, &value)| value == index as u32));
        }
    }

    #[test]
    fn disjoint_ranges_share_one_slice() {
        let mut values = [0u32; 4];
        let shared = SharedMut::new(&mut values);
        std::thread::scope(|scope| {
            for (index, value) in [3, 5, 7, 9].into_iter().enumerate() {
                scope.spawn(move || {
                    // SAFETY: each scoped worker owns one distinct index.
                    unsafe { shared.write(index, value) };
                });
            }
        });
        assert_eq!(values, [3, 5, 7, 9]);
    }

    #[test]
    fn initializes_vector_without_default_values() {
        let mut values = UninitVec::new(3);
        let writer = values.writer();
        // SAFETY: each in-bounds slot is initialized exactly once.
        unsafe {
            writer.write(0, String::from("a"));
            writer.write(1, String::from("b"));
            writer.write(2, String::from("c"));
        }
        // SAFETY: all writers ended and all three slots were initialized.
        let values = unsafe { values.assume_init() };
        assert_eq!(values, ["a", "b", "c"]);
    }
}

#[cfg(test)]
mod spare_tests {
    use super::UninitVec;
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };
    struct Item(Arc<AtomicUsize>, usize);
    impl Drop for Item {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }
    #[test]
    fn initialized_prefix_can_grow_without_copying_or_dropping_spare_slots() {
        let drops = Arc::new(AtomicUsize::new(0));
        let mut slots = UninitVec::with_spare::<3>(2);
        let writer = slots.writer();
        assert_eq!(writer.len(), 2);
        // SAFETY: each of the two exposed slots is initialized once.
        unsafe {
            writer.write(0, Item(drops.clone(), 0));
            writer.write(1, Item(drops.clone(), 1));
        }
        // SAFETY: all exposed slots are initialized and writers have ended.
        let mut values = unsafe { slots.assume_init() };
        assert_eq!(values.len(), 2);
        assert!(values.capacity() >= 5);
        let pointer = values.as_ptr();
        for index in 2..5 {
            values.push(Item(drops.clone(), index));
        }
        assert_eq!(values.as_ptr(), pointer);
        assert_eq!(values.iter().map(|item| item.1).collect::<Vec<_>>(), [0, 1, 2, 3, 4]);
        drop(values);
        assert_eq!(drops.load(Ordering::Relaxed), 5);
    }
    #[test]
    #[should_panic(expected = "uninitialized vector capacity overflow")]
    fn spare_capacity_overflow_is_checked_before_allocation() {
        let _ = UninitVec::<()>::with_spare::<1>(usize::MAX);
    }
}
