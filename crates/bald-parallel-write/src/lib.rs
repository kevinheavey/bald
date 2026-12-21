//! Disjoint parallel writes. Workers may share a mutable allocation when
//! every write is in bounds and no two live writes overlap; uninitialized
//! storage may become `T` only after every exposed slot has been written
//! exactly once. Call sites document the domain facts that prove this.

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

    /// Borrow the complete allocation for one writer.
    ///
    /// # Safety
    ///
    /// For the returned borrow's duration, no other access through this or a
    /// copied `SharedMut` may overlap it.
    #[inline(always)]
    pub unsafe fn as_mut_slice(self) -> &'a mut [T] {
        // SAFETY: construction retains the original mutable borrow; the caller
        // supplies the non-overlap guarantee required to materialize another.
        unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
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

    /// Copy values into an in-bounds range owned by the current writer.
    ///
    /// # Safety
    ///
    /// The destination must be in bounds, disjoint from `source`, and must not
    /// overlap any concurrent access. The caller owns any drop implications of
    /// replacing destination values or subsequently forgetting source values.
    #[inline(always)]
    pub unsafe fn copy_from_nonoverlapping(&self, start: usize, source: *const T, len: usize) {
        debug_assert!(start <= self.len && len <= self.len - start);
        // SAFETY: bounds, source validity, and disjointness are the caller's
        // contract.
        unsafe { std::ptr::copy_nonoverlapping(source, self.ptr.add(start), len) };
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

    /// Prefault in 256 KiB runs to reduce page-table lock contention during
    /// scatter. On ruff, 2 MiB runs split a 3 MB array across just two
    /// workers and took 0.75 ms versus 0.2 ms with 256 KiB runs.
    pub fn prefault(&mut self, par: &bald_par::Par) {
        prefault_uninit(par, &mut self.slots);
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

/// Fault in the pages of uninitialized `slots` in parallel 256 KiB runs,
/// before writers that scatter across them each take their page-table lock
/// (see [`UninitVec::prefault`]).
pub fn prefault_uninit<T>(par: &bald_par::Par, slots: &mut [MaybeUninit<T>]) {
    const RUN: usize = 256 << 10;
    const PAGE: usize = 4096;
    let bytes = std::mem::size_of_val(slots);
    if bytes < 2 * PAGE {
        return;
    }
    let base = slots.as_mut_ptr() as usize;
    let (first, end) = (base.next_multiple_of(PAGE), base + bytes);
    let runs = (first / RUN..end.div_ceil(RUN)).collect::<Vec<_>>();
    use rayon::prelude::*;
    par.iter(&runs).with_max_len(1).for_each(|&run| {
        let mut page = (run * RUN).max(first);
        while page < (run + 1) * RUN && page < end {
            // SAFETY: a page start inside `slots`; the slots are uninitialized,
            // so no value is overwritten, and no writer exists while they are
            // borrowed mutably.
            unsafe { std::ptr::write_volatile(page as *mut u8, 0) };
            page += PAGE;
        }
    });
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

/// Expose an initialized prefix of a `MaybeUninit` slice.
///
/// # Safety
///
/// `len` must not exceed `slots.len()`, and every slot below `len` must contain
/// a valid `T`. No mutable access to those slots may overlap the returned slice.
#[inline(always)]
pub unsafe fn assume_init_prefix<T>(slots: &[MaybeUninit<T>], len: usize) -> &[T] {
    debug_assert!(len <= slots.len());
    // SAFETY: `MaybeUninit<T>` has `T`'s layout and initialization is the
    // caller's contract.
    unsafe { std::slice::from_raw_parts(slots.as_ptr().cast::<T>(), len) }
}

/// Expose an initialized mutable prefix of a `MaybeUninit` slice.
///
/// # Safety
///
/// `len` must not exceed `slots.len()`, every slot below it must contain a
/// valid `T`, and no other access may overlap the returned slice.
#[inline(always)]
pub unsafe fn assume_init_prefix_mut<T>(slots: &mut [MaybeUninit<T>], len: usize) -> &mut [T] {
    debug_assert!(len <= slots.len());
    // SAFETY: `MaybeUninit<T>` has `T`'s layout and initialization is the
    // caller's contract.
    unsafe { std::slice::from_raw_parts_mut(slots.as_mut_ptr().cast::<T>(), len) }
}

/// Expose a completely initialized mutable `MaybeUninit` slice as `T`.
///
/// # Safety
///
/// Every slot must contain a valid `T`, and no other access may overlap the
/// returned slice.
#[inline(always)]
pub unsafe fn assume_init_mut<T>(slots: &mut [MaybeUninit<T>]) -> &mut [T] {
    // SAFETY: the caller guarantees initialization of the whole slice.
    unsafe { slots.assume_init_mut() }
}

/// Concatenate `parts` in order, moving each part on its own worker. A
/// serial flatten of large per-file or per-shard results copies every
/// element on one thread and repeatedly grows the destination.
pub fn par_flatten<T: Send>(par: &bald_par::Par, parts: Vec<Vec<T>>) -> Vec<T> {
    par_flatten_with_capacity(par, parts, 0)
}

/// Like [`par_flatten`], leaving room to append up to `capacity` total elements.
pub fn par_flatten_with_capacity<T: Send>(par: &bald_par::Par, parts: Vec<Vec<T>>, capacity: usize) -> Vec<T> {
    use rayon::prelude::*;
    let total: usize = parts.iter().map(Vec::len).sum();
    // ZST lengths can overflow the sum without allocating; retain the old
    // rejection path for nonempty parts whose wrapped total is zero.
    if total == 0 && parts.iter().all(Vec::is_empty) {
        return Vec::with_capacity(capacity);
    }
    let mut out: Vec<T> = Vec::with_capacity(total.max(capacity));
    let slots = split_parts(&mut out.spare_capacity_mut()[..total], parts.iter().map(Vec::len));
    par.into_iter(slots).zip(parts).for_each(|(slot, part)| move_part(slot, part));
    // SAFETY: the disjoint slots cover exactly `total` elements, and each
    // slot received one value from the part of the same length.
    unsafe { out.set_len(total) };
    out
}

#[inline(always)]
fn split_parts<T>(
    mut rest: &mut [MaybeUninit<T>],
    lengths: impl ExactSizeIterator<Item = usize>,
) -> Vec<&mut [MaybeUninit<T>]> {
    let mut slots = Vec::with_capacity(lengths.len());
    for len in lengths {
        let (head, tail) = rest.split_at_mut(len);
        slots.push(head);
        rest = tail;
    }
    slots
}

#[inline(always)]
fn move_part<T>(slots: &mut [MaybeUninit<T>], part: impl IntoIterator<Item = T>) {
    for (slot, value) in slots.iter_mut().zip(part) {
        slot.write(value);
    }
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

#[cfg(kani)]
fn bitmap(ids: [u8; 3]) -> [u64; 2] {
    let mut words = [0u64; 2];
    for i in ids {
        words[i as usize / 64] |= 1u64 << (i % 64);
    }
    words
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn bitmap_is_order_independent() {
    let [a, b, c]: [u8; 3] = kani::any();
    kani::assume(a < 128 && b < 128 && c < 128);
    // Adjacent swaps generate every permutation.
    let words = bitmap([a, b, c]);
    let first = bitmap([b, a, c]);
    let last = bitmap([a, c, b]);
    assert!(words[0] == first[0] && words[1] == first[1]);
    assert!(words[0] == last[0] && words[1] == last[1]);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn three_ranks() {
    let ids: [u8; 3] = kani::any();
    let [a, b, c] = ids;
    // Every set of three distinct ordinals has a unique sorted order.
    // The bitmap is built by OR and the rank lookup is independent of
    // insertion order, so each such set only needs to be checked once.
    kani::assume(a < b && b < c && c < 128);
    let words = bitmap(ids);
    // Exercise both a word boundary within a block and a block boundary.
    let (starts, count) = if kani::any() {
        ordinal_starts::<1>(&words, &words.map(|w| w.count_ones() as usize))
    } else {
        ordinal_starts::<2>(&words, &[words[0].count_ones() as usize + words[1].count_ones() as usize])
    };
    assert!(count == ids.len());
    assert!(ordinal_rank(&words, &starts, a as usize) == 0);
    assert!(ordinal_rank(&words, &starts, b as usize) == 1);
    assert!(ordinal_rank(&words, &starts, c as usize) == 2);
}

#[inline(always)]
fn mark_ordinals<T>(words: &[std::sync::atomic::AtomicU64], part: &[(usize, T)]) {
    for &(ordinal, _) in part {
        words[ordinal / 64].fetch_or(1 << (ordinal % 64), std::sync::atomic::Ordering::Relaxed);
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
    let start = out.len();
    out.reserve(total);
    let spare = &mut out.spare_capacity_mut()[..total];
    let mut pieces = Vec::with_capacity(runs.len());
    let mut rest = spare;
    for run in &runs {
        let (piece, tail) = rest.split_at_mut(run.len());
        pieces.push((piece, *run));
        rest = tail;
    }
    let write = |par: &bald_par::Par| {
        use rayon::prelude::*;
        par.into_iter(pieces).for_each(|(piece, run)| {
            for (slot, &value) in piece.iter_mut().zip(run) {
                slot.write(value);
            }
        });
    };
    match pool {
        Some(pool) => par.install_in(pool, write),
        None => write(par),
    }
    // SAFETY: the pieces partition the first `total` spare slots, and every
    // slot of each piece was written from its equally long run.
    unsafe { out.set_len(start + total) };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefaulted_slots_take_every_write() {
        // Unaligned lengths spanning several 2 MiB runs, and tiny ones.
        for len in [0, 3, 1 << 10, (5 << 20) / 4 + 3] {
            let mut slots = UninitVec::<u32>::new(len);
            bald_test_support_par::par(|par| slots.prefault(par));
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
